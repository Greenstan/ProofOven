#!/usr/bin/env python3
"""Reproduce the corpus numbers quoted in plan.md §0, §5 and §6.

Usage:  python3 -I verdict_impact.py <repo-root> <path-to-oven-binary>

Source-level and approximate: a file is "unchecked" if it uses a tactic or claim
form whose precondition the prover does not check (spec 14 PRF-11/PRF-14), judged
from the source text. Bakes run in a scratch directory, never inside the repo.
"""
import collections, os, re, subprocess, sys, tempfile, time

root, oven = sys.argv[1], sys.argv[2]
scratch = tempfile.mkdtemp(prefix="po-impact-")


def oven_files():
    for base in ("tests", "benchmarks"):
        for dp, dn, fn in os.walk(os.path.join(root, base)):
            dn[:] = [d for d in dn if d not in ("target", "node_modules")]
            for f in sorted(fn):
                if f.endswith(".oven"):
                    yield os.path.join(dp, f)


def strip_comments(s):
    return re.sub(r"//.*", "", s)


def bake(path):
    q = subprocess.run([oven, "bake", "--format", "plain", path], capture_output=True,
                       text=True, timeout=90, cwd=scratch)
    return q.returncode == 0 and "BAKED" in q.stdout


# --- §0 / C3: corpus shape -------------------------------------------------------
games = pgames = simcites = simdecl = protos = scen = 0
for p in oven_files():
    s = strip_comments(open(p, errors="replace").read())
    for m in re.finditer(r"^\s*game\s+\w+\s*(\(([^)]*)\))?\s*[:=]", s, re.M):
        games += 1
        pgames += bool(m.group(2) and m.group(2).strip())
    simcites += len(re.findall(r"\bcase\b[^\n]*\busing\s+\w+", s))
    simdecl += len(re.findall(r"^\s*simulator\s+\w+", s, re.M))
    if re.search(r"^\s*protocol\s+\w+", s, re.M):
        protos += 1
        scen += bool(re.search(r"^\s*scenario\b", s, re.M))
print(f"games={games} with_params={pgames} case-using-sim={simcites} "
      f"simulator_decls={simdecl} protocol_files={protos} with_scenario={scen}")

# --- §5 / §6: which BAKED L3 files rely on unchecked steps -----------------------
rows, times = [], []
for p in oven_files():
    s = strip_comments(open(p, errors="replace").read())
    if not re.search(r"^\s*level\s+L3", s, re.M) or not re.search(r"^\s*(theorem|lemma)\s", s, re.M):
        continue
    t = time.time()
    try:
        ok = bake(p)
    except subprocess.TimeoutExpired:
        rows.append((p, False, [])); continue
    times.append(time.time() - t)
    reds = set(re.findall(r"^\s*reduction\s+(\w+)", s, re.M))
    sims = set(re.findall(r"^\s*simulator\s+(\w+)", s, re.M))
    why = set()
    for tac, arg in re.findall(r"\bby\s+(\w+)([^\n|]*)", s):
        a = arg.strip()
        if tac in ("egg", "canonicalize", "rewrite"):
            if a.startswith("("):
                why.add("egg with rule hints")
        elif tac == "reduce":
            m = re.search(r"using\s+(\w+)", a)
            if not m or m.group(1) not in reds:
                why.add("reduce with undeclared reduction")
        elif tac != "synthesize":
            why.add(tac)
    if re.search(r"claim:.*\brealizes\b", s):
        why.add("realizes claim")
    if set(re.findall(r"using\s+(Sim\w*)", s)) - sims:
        why.add("undeclared simulator")
    rows.append((p, ok, sorted(why)))

baked = [r for r in rows if r[1]]
print(f"L3 files with theorems={len(rows)} BAKED={len(baked)} "
      f"BAKED-using-only-checked-steps={sum(1 for r in baked if not r[2])}")
for k, v in collections.Counter(w for r in baked for w in r[2]).most_common():
    print(f"  {v:3d} files  {k}")
times.sort()
if times:
    print("bake wall time s: median %.3f p95 %.3f max %.3f"
          % (times[len(times) // 2], times[int(len(times) * .95)], times[-1]))

# --- §5 item 2: strip egg hints where they are the only unchecked ingredient -----
only = [r for r in baked if r[2] == ["egg with rule hints"]]
still, fail = 0, []
for p, _, _ in only:
    s = re.sub(r"\bby\s+(egg|canonicalize|rewrite)\s*\([^)\n]*\)", r"by \1", open(p).read())
    tmp = os.path.join(scratch, "stripped.oven")
    open(tmp, "w").write(s)
    if bake(tmp):
        still += 1
    else:
        fail.append(os.path.relpath(p, root))
print(f"hinted-egg-only files={len(only)} still BAKED with hints stripped={still}")
for f in fail:
    print("  no longer BAKED:", f)
