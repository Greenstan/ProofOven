use std::io::Read;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

fn spawn_pipe_reader<R: Read + Send + 'static>(pipe: R) -> std::sync::mpsc::Receiver<Vec<u8>> {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut reader = pipe;
        let mut buf = [0u8; 8192];
        loop {
            match reader.read(&mut buf) {
                Ok(0) => break,
                Ok(n) => {
                    if tx.send(buf[..n].to_vec()).is_err() {
                        break;
                    }
                }
                Err(_) => break,
            }
        }
    });
    rx
}

fn drain_receiver(rx: &std::sync::mpsc::Receiver<Vec<u8>>, budget: Duration) -> String {
    let mut out = Vec::new();
    let deadline = Instant::now() + budget;
    loop {
        let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
            break;
        };
        match rx.recv_timeout(rem) {
            Ok(chunk) => out.extend_from_slice(&chunk),
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => break,
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => break,
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn kill_child_subtree(child: &mut std::process::Child) {
    #[cfg(unix)]
    {
        let pid = child.id().to_string();
        let _ = Command::new("pkill")
            .args(["-KILL", "-P", &pid])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
    let _ = child.kill();
    let _ = child.wait();
}

/// Shared non-deadlocking subprocess runner with wall-clock timeout, child-subtree
/// cleanup, and bounded pipe draining (never blocks on `join()` if a grandchild
/// holds stdout/stderr open).
pub(crate) fn run_command_with_timeout(
    mut cmd: Command,
    timeout: Duration,
) -> Result<(String, String, Option<i32>, bool), String> {
    let mut child = cmd.spawn().map_err(|e| format!("failed to spawn: {e}"))?;
    let stdout_pipe = child.stdout.take().ok_or("missing stdout pipe")?;
    let stderr_pipe = child.stderr.take().ok_or("missing stderr pipe")?;

    let out_rx = spawn_pipe_reader(stdout_pipe);
    let err_rx = spawn_pipe_reader(stderr_pipe);

    let deadline = Instant::now() + timeout;
    let mut timed_out = false;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if Instant::now() >= deadline {
                    timed_out = true;
                    #[cfg(unix)]
                    {
                        let pid = child.id().to_string();
                        let _ = Command::new("pkill")
                            .args(["-KILL", "-P", &pid])
                            .stdout(Stdio::null())
                            .stderr(Stdio::null())
                            .status();
                    }
                    let _ = child.kill();
                    let st = child.wait().ok();
                    break st;
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            Err(e) => {
                kill_child_subtree(&mut child);
                return Err(format!("wait error: {e}"));
            }
        }
    };

    let drain_budget = Duration::from_millis(500);
    let stdout = drain_receiver(&out_rx, drain_budget);
    let stderr = drain_receiver(&err_rx, drain_budget);
    Ok((stdout, stderr, status.and_then(|s| s.code()), timed_out))
}
