#![forbid(unsafe_code)]

//! Deterministic 1,000-case AST <-> VM differential fuzzer (Wave W7).
//!
//! Uses a fixed-seed xorshift64 PRNG to generate 1,000 varied `.oven` programs
//! spanning integer/float/ModInt/GF arithmetic, bitwise & shift/rotate ops,
//! exact-width `Bits`, `Byte`, `Range`, `Struct`, `Enum` match, `List`/`Map`
//! literals & indexing, closures, default/named args, `if`/`for`/`while`/`loop`,
//! slices (`..`/`..=`), and stdlib calls (`SHA256`, `BLAKE3`, `AES_GCM`,
//! `ChaCha20_Poly1305`, `xor_bytes`, `declassify`, `Matrix * Bytes/Bits`),
//! asserting 100% parity between `roast_file_ast_only` and `roast_file` with
//! `vm_strict: true` on both `Ok(Value)` and `Err` status.

use proofoven_eval::{roast_file, roast_file_ast_only, EvalOptions};
use proofoven_syntax::parse;

struct XorShift64 {
    state: u64,
}

impl XorShift64 {
    fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 { 0x9e37_79b9_7f4a_7c15 } else { seed },
        }
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }

    fn range_u64(&mut self, lo: u64, hi_excl: u64) -> u64 {
        lo + (self.next_u64() % (hi_excl - lo))
    }

    fn range_i64(&mut self, lo: i64, hi_incl: i64) -> i64 {
        let span = (hi_incl as i128 - lo as i128 + 1) as u64;
        lo + (self.next_u64() % span) as i64
    }

    fn bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    fn hex_bytes(&mut self, len: usize) -> String {
        use std::fmt::Write;
        let mut s = String::with_capacity(len * 2);
        for _ in 0..len {
            let b = (self.next_u64() & 0xff) as u8;
            let _ = write!(&mut s, "{b:02x}");
        }
        s
    }
}

fn vm_strict_opts() -> EvalOptions {
    EvalOptions {
        vm_strict: true,
        ..EvalOptions::default()
    }
}

fn gen_int_arith(rng: &mut XorShift64) -> String {
    let a = rng.range_i64(-500, 500);
    let b = rng.range_i64(-50, 50);
    let c = rng.range_i64(1, 25);
    let d = rng.range_i64(-10, 10);
    let ops = ["+", "-", "*"];
    let op1 = ops[(rng.next_u64() as usize) % ops.len()];
    let op2 = ops[(rng.next_u64() as usize) % ops.len()];
    let use_zero_div = rng.range_u64(0, 10) == 0;
    let div_rhs = if use_zero_div { 0 } else { b };
    format!(
        r#"fn entry(a: Int, b: Int, c: Int, d: Int):
  t1 = (a {op1} b) {op2} c
  t2 = t1 / c
  t3 = t1 % c
  t4 = if d >= 0 then (a + d) else (-a - d)
  t5 = t2 + t3 + t4
  t6 = (a < b) and (c > 0)
  t7 = (a == b) or (d != 0)
  t8 = a / ({div_rhs})
  return (t1, t2, t3, t4, t5, t6, t7, t8)
entry({a}, {b}, {c}, {d})
"#
    )
}

fn gen_float_arith(rng: &mut XorShift64) -> String {
    let a = rng.range_i64(-200, 200);
    let b = rng.range_i64(-200, 200);
    let fa = (a as f64) + ((rng.range_u64(0, 100) as f64) * 0.25);
    let fb = (b as f64) + 0.5;
    let cmp_large = rng.bool();
    if cmp_large {
        let off = rng.range_i64(-1, 2);
        format!(
            r#"fn entry(fa: Float, fb: Float, off: Int):
  big = (1 << 53) + off
  fbig = float(1 << 53)
  return (fa + fb, fa - fb, fa * fb, big == fbig, big > fbig, big < fbig)
entry({fa:.2}, {fb:.2}, {off})
"#
        )
    } else {
        format!(
            r#"fn entry(a: Int, fa: Float, fb: Float):
  s = fa + fb
  d = fa - fb
  p = float(a) * 0.5
  return (s, d, p, s >= d, p == float(a) * 0.5)
entry({a}, {fa:.2}, {fb:.2})
"#
        )
    }
}

fn gen_modint_arith(rng: &mut XorShift64) -> String {
    const PRIMES: [i64; 6] = [5, 7, 11, 13, 17, 257];
    const COMPOSITES: [i64; 3] = [6, 12, 15];
    let mode = rng.range_u64(0, 6);
    if mode == 0 {
        let p1 = PRIMES[(rng.next_u64() as usize) % 3];
        let p2 = PRIMES[3 + (rng.next_u64() as usize) % 3];
        let a = rng.range_i64(0, 50);
        let b = rng.range_i64(0, 50);
        return format!(
            r#"fn entry(p1: Int, p2: Int, a: Int, b: Int):
  r1 = Z(p1)
  r2 = Z(p2)
  x = r1(a)
  y = r2(b)
  return x < y
entry({p1}, {p2}, {a}, {b})
"#
        );
    }
    let modulus = if mode == 1 {
        COMPOSITES[(rng.next_u64() as usize) % COMPOSITES.len()]
    } else {
        PRIMES[(rng.next_u64() as usize) % PRIMES.len()]
    };
    let a = rng.range_i64(-30, 80);
    let b = rng.range_i64(-30, 80);
    format!(
        r#"fn entry(m: Int, a: Int, b: Int):
  r = Z(m)
  x = r(a)
  y = r(b)
  s = x + y
  d = x - y
  p = x * y
  inv_x = x^-1
  return (s, d, p, x * inv_x, x == y, s != d)
entry({modulus}, {a}, {b})
"#
    )
}

fn gen_gf_and_matrix_ops(rng: &mut XorShift64) -> String {
    let mode = rng.range_u64(0, 6);
    let a = rng.range_u64(0, 256);
    let b = rng.range_u64(0, 256);
    match mode {
        0 => format!(
            r#"fn entry(a: Int, b: Int):
  f1 = GF(2^8)
  f2 = GF(2^8, 0x11d)
  x = f1(a)
  y = f2(b)
  return x + y
entry({a}, {b})
"#
        ),
        1 => format!(
            r#"fn entry(a: Int, b: Int):
  f = GF(2^8, 0x11d)
  x = f(a)
  y = f(b)
  return (str(x), str(x + y), str(x * y), str(x - y))
entry({a}, {b})
"#
        ),
        2 => {
            let vhex = rng.hex_bytes(2);
            let c0 = rng.range_u64(1, 16);
            let c1 = rng.range_u64(1, 16);
            let c2 = rng.range_u64(1, 16);
            let c3 = rng.range_u64(1, 16);
            format!(
                r#"fn entry(v: Bytes):
  f = GF(2^8)
  m = Matrix(f, [[{c0}, {c1}], [{c2}, {c3}]])
  r = m * v
  return (str(r[0]), str(r[1]))
entry(hex"{vhex}")
"#
            )
        }
        3 => {
            let v16 = rng.range_u64(0, 65536);
            format!(
                r#"fn entry(v: Bits(16)):
  f = GF(2^8)
  m = Matrix(f, [[2, 3], [1, 2]])
  r = m * v
  return (str(r[0]), str(r[1]))
entry(bits({v16}, 16))
"#
            )
        }
        4 => {
            let vhex = rng.hex_bytes(2);
            format!(
                r#"fn entry(v: Bytes):
  return v + 1
entry(hex"{vhex}")
"#
            )
        }
        _ => format!(
            r#"fn entry(a: Int, b: Int):
  f = GF(2^8)
  x = f(a)
  y = f(b)
  inv_x = x^-1
  return (str(x), str(x * inv_x), x == y, str(x * y))
entry({a}, {b})
"#
        ),
    }
}

fn gen_bitwise_and_byte(rng: &mut XorShift64) -> String {
    let mode = rng.range_u64(0, 6);
    let b1 = rng.range_u64(0, 256);
    let b2 = rng.range_u64(0, 256);
    let s = rng.range_u64(0, 9);
    let iv = rng.range_i64(-1024, 1024);
    match mode {
        0 => format!(
            r#"fn entry(x: Byte, y: Int):
  return x xor y
entry(Byte({b1}), {})
"#,
            if rng.bool() { 256 } else { -1 }
        ),
        1 => format!(
            r#"fn entry(x: Byte, y: Byte, s: Int):
  return (x xor y, x & y, x | y, x << s, x >> s, x <<< s, x >>> s, ~x)
entry(Byte({b1}), Byte({b2}), {s})
"#
        ),
        2 => {
            let sh = rng.range_u64(0, 129);
            format!(
                r#"fn entry(a: Int, s: Int):
  return (a << s, a >> s, a <<< s, a >>> s, ~a, a xor 0x55aa)
entry({iv}, {sh})
"#
            )
        }
        3 => {
            let bad_byte = if rng.bool() { 300 } else { -5 };
            format!(
                r#"fn entry(v: Int):
  return Byte(v)
entry({bad_byte})
"#
            )
        }
        4 => {
            let bad_sh = if rng.bool() { -1 } else { 9 };
            format!(
                r#"fn entry(x: Byte, s: Int):
  return x << s
entry(Byte({b1}), {bad_sh})
"#
            )
        }
        _ => {
            let nbytes = rng.range_u64(1, 5) as usize;
            let pfx = rng.hex_bytes(nbytes);
            let use_int = rng.bool();
            if use_int {
                format!(
                    r#"fn entry(p: Bytes, a: Int, b: Int):
  c1 = p || [a, b]
  c2 = [a, b] || p
  return (c1, c2, len(c1), len(c2))
entry(hex"{pfx}", {b1}, {b2})
"#
                )
            } else {
                format!(
                    r#"fn entry(p: Bytes, a: Byte, b: Byte):
  c1 = p || [a, b]
  c2 = [a, b] || p
  return (c1, c2, len(c1), len(c2))
entry(hex"{pfx}", Byte({b1}), Byte({b2}))
"#
                )
            }
        }
    }
}

fn gen_exact_bits(rng: &mut XorShift64) -> String {
    const WIDTHS: [u64; 6] = [4, 7, 8, 12, 16, 24];
    let w = WIDTHS[(rng.next_u64() as usize) % WIDTHS.len()];
    let max_val = 1u64 << w;
    let v = rng.range_u64(0, max_val);
    let mode = rng.range_u64(0, 5);
    match mode {
        0 => {
            let rot = rng.range_u64(0, w + 1);
            format!(
                r#"fn entry(v: Int, w: Int, r: Int):
  b = bits(v, w)
  return (b, len(b), int(b), bytes(b), str(b), int(rotl(b, r)), int(rotr(b, r)))
entry({v}, {w}, {rot})
"#
            )
        }
        1 => {
            let w2 = WIDTHS[(rng.next_u64() as usize) % WIDTHS.len()];
            let v2 = rng.range_u64(0, 1u64 << w2);
            format!(
                r#"fn entry():
  a = {v}:{w}
  b = {v2}:{w2}
  c = a || b
  return (a, b, c, len(c), int(c), str(c))
entry()
"#
            )
        }
        2 => {
            let start = rng.range_u64(0, w);
            let sw = rng.range_u64(0, w - start + 1);
            format!(
                r#"fn entry(v: Int, w: Int, st: Int, sw: Int):
  b = bits(v, w)
  sl = __bit_slice(b, st, sw)
  return (sl, len(sl), int(sl), str(sl))
entry({v}, {w}, {start}, {sw})
"#
            )
        }
        3 => {
            let sh = rng.range_u64(0, w + 1);
            format!(
                r#"fn entry(v: Int, w: Int, s: Int):
  b = bits(v, w)
  return (b << s, b >> s, b <<< s, b >>> s)
entry({v}, {w}, {sh})
"#
            )
        }
        _ => {
            let too_big = max_val + rng.range_u64(0, 5);
            format!(
                r#"fn entry(v: Int, w: Int):
  return bits(v, w)
entry({too_big}, {w})
"#
            )
        }
    }
}

fn gen_range_ops(rng: &mut XorShift64) -> String {
    let start = rng.range_i64(-8, 8);
    let end = rng.range_i64(-8, 12);
    let inclusive = rng.bool();
    let sep = if inclusive { "..=" } else { ".." };
    let probe = rng.range_i64(-10, 14);
    let do_rev = rng.bool();
    if do_rev {
        format!(
            r#"fn entry(s: Int, e: Int, p: Int):
  r = reversed(s{sep}e)
  acc = 0
  for i in s{sep}e:
    acc = acc + i
  return (len(r), str(r), p in r, list(r), acc)
entry({start}, {end}, {probe})
"#
        )
    } else {
        format!(
            r#"fn entry(s: Int, e: Int, p: Int):
  r = s{sep}e
  acc = 0
  for i in r:
    acc = acc + i
  return (r, len(r), str(r), p in r, list(r), acc)
entry({start}, {end}, {probe})
"#
        )
    }
}

fn gen_struct_ops(rng: &mut XorShift64) -> String {
    let a = rng.range_i64(-100, 100);
    let b = rng.range_i64(-100, 100);
    let c = rng.range_i64(-100, 100);
    let mode = rng.range_u64(0, 6);
    match mode {
        0 => format!(
            r#"struct Pair:
  x: Int
  y: Int
fn entry(a: Int, b: Int, c: Int):
  p = Pair(a, b)
  p.x = c
  return (p.x, p.y, str(p))
entry({a}, {b}, {c})
"#
        ),
        1 => format!(
            r#"struct Pair:
  x: Int
  y: Int
fn entry(p: Pair):
  return (p.x, p.y, p.x + p.y)
entry(Pair(y = {b}, x = {a}))
"#
        ),
        2 => format!(
            r#"struct S:
  a: Int
fn entry(v: Int):
  s = S(v)
  s.b = 9
  return s.a
entry({a})
"#
        ),
        3 => format!(
            r#"struct S:
  a: Int
fn entry(v: Int):
  s = S(v)
  s.__type = "Map"
  return s.a
entry({a})
"#
        ),
        4 => format!(
            r#"struct S:
  a: Int
  b: Int
fn entry(v: Int):
  return S(v)
entry({a})
"#
        ),
        _ => format!(
            r#"struct S:
  a: Int
fn entry(v: Int):
  s = S(v)
  return keys(s)
entry({a})
"#
        ),
    }
}

fn gen_enum_match(rng: &mut XorShift64) -> String {
    let pick = rng.range_u64(0, 5);
    let x = rng.range_i64(-50, 50);
    match pick {
        0 => format!(
            r#"module M:
  enum Gate:
    Open
    Closed
  fn id_gate(g: Gate) -> Gate:
    return g
g = M.id_gate(M.Gate.Open)
match g:
  M.Gate.Open => {x}
  M.Gate.Closed => 0
"#
        ),
        1 => format!(
            r#"module M:
  enum Gate:
    Open
    Closed
  fn id_gate(g: Gate) -> Gate:
    return g
g = M.id_gate(M.Gate.Closed)
match g:
  M.Gate.Open => 1
  M.Gate.Closed => {x}
"#
        ),
        2 => format!(
            r#"enum Auth:
  Allow
  Deny
enum Other:
  Allow
fn check_auth(a: Auth) -> Auth:
  return a
check_auth(Other.Allow)
"#
        ),
        3 => format!(
            r#"enum Msg:
  Empty
  Val(Int)
fn mk(n: Int):
  return if n >= 0 then Msg.Val(n) else Msg.Empty
m = mk({x})
match m:
  Msg.Val(k) => k + 1
  Msg.Empty => -1
"#
        ),
        _ => format!(
            r#"enum Color:
  Red
  Blue
fn get_n(v: Int) -> Int:
  return v
n = get_n({x})
match n:
  Red => 111
  _ => n + 2
"#
        ),
    }
}

fn gen_list_map_and_slice(rng: &mut XorShift64) -> String {
    let len = rng.range_u64(2, 7) as usize;
    let vals: Vec<i64> = (0..len).map(|_| rng.range_i64(-20, 40)).collect();
    let list_lit = vals
        .iter()
        .map(i64::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let idx = rng.range_i64(-(len as i64) - 1, len as i64 + 1);
    let s = rng.range_i64(0, len as i64);
    let e = rng.range_i64(0, len as i64);
    let inclusive = rng.bool();
    let sep = if inclusive { "..=" } else { ".." };
    let mode = rng.range_u64(0, 4);
    match mode {
        0 => format!(
            r#"const BK = "alpha"
fn entry(k: Str, v: Int):
  m = {{ BK: v, beta: v + 1 }}
  return (m["alpha"], m.beta, len(m), k in m, len(keys(m)), len(values(m)))
entry("alpha", {})
"#,
            vals[0]
        ),
        1 => format!(
            r#"fn entry(xs: Int[*], i: Int, s: Int, e: Int):
  sl = xs[s{sep}e]
  xs2 = push(xs, 99)
  return (xs[i], sl, len(xs2), 99 in xs2)
entry([{list_lit}], {idx}, {s}, {e})
"#
        ),
        2 => {
            let hx = rng.hex_bytes(6);
            let bs = rng.range_i64(0, 6);
            let be = rng.range_i64(0, 6);
            format!(
                r#"fn entry(b: Bytes, s: Int, e: Int):
  return (b[s{sep}e], len(b), b.to_hex())
entry(hex"{hx}", {bs}, {be})
"#
            )
        }
        _ => {
            let ss = rng.range_i64(0, 6);
            let se = rng.range_i64(0, 6);
            format!(
                r#"fn entry(st: Str, s: Int, e: Int):
  return (st[s{sep}e], len(st), "bc" in st)
entry("abcdef", {ss}, {se})
"#
            )
        }
    }
}

fn gen_closure_and_args(rng: &mut XorShift64) -> String {
    let a = rng.range_i64(-50, 50);
    let b = rng.range_i64(-50, 50);
    let d = rng.range_i64(1, 20);
    let mode = rng.range_u64(0, 4);
    match mode {
        0 => format!(
            r#"fn apply_twice(f: Fn, x: Int) -> Int:
  return f(f(x))
base = {d}
inc = (x: Int) => x + base
apply_twice(inc, {a})
"#
        ),
        1 => format!(
            r#"fn apply0(f: Fn) -> Int:
  return f()
d = {d}
g = (x: Int = d) => x * 3 + {a}
apply0(g)
"#
        ),
        2 => format!(
            r#"fn combo(a: Int, b: Int, c: Int = {d}) -> Int:
  return a * 100 + b * 10 + c
fn entry(x: Int, y: Int, z: Int) -> (Int, Int, Int, Int):
  return (combo(x, y, z), combo(x, y), combo(b = y, a = x, c = z), combo(x, b = y, c = z))
entry({a}, {b}, {d})
"#
        ),
        _ => format!(
            r#"fn AES_CTR(a: Int, b: Int) -> Int:
  return a * 10 + b
fn entry(x: Int, y: Int) -> Int:
  return AES_CTR(b = y, a = x)
entry({a}, {b})
"#
        ),
    }
}

fn gen_control_flow(rng: &mut XorShift64) -> String {
    let n = rng.range_i64(1, 12);
    let skip = rng.range_i64(0, n);
    let cond = rng.bool();
    let mode = rng.range_u64(0, 3);
    match mode {
        0 => format!(
            r#"fn entry(n: Int, skip: Int) -> Int:
  acc = 0
  i = 0
  loop:
    i = i + 1
    if i == skip:
      continue
    acc = acc + i
    if i >= n:
      break
  return acc
entry({n}, {skip})
"#
        ),
        1 => format!(
            r#"fn entry(n: Int) -> Int:
  acc = 0
  i = 0
  while i < n:
    i = i + 1
    if (i % 2) == 0:
      acc = acc + i * 2
    else:
      acc = acc + i
  return acc
entry({n})
"#
        ),
        _ => format!(
            r#"fn entry(flag: Bool, n: Int):
  a = flag and 123
  b = (not flag) or 456
  return (a, b, n)
entry({cond}, {n})
"#
        ),
    }
}

fn gen_stdlib_calls(rng: &mut XorShift64) -> String {
    let mode = rng.range_u64(0, 5);
    let pt_len = rng.range_u64(0, 33) as usize;
    let pt = rng.hex_bytes(pt_len);
    let aad_len = rng.range_u64(0, 17) as usize;
    let aad = rng.hex_bytes(aad_len);
    let nonce = rng.hex_bytes(12);
    match mode {
        0 => {
            let k16 = rng.hex_bytes(16);
            format!(
                r#"fn entry(k: Bytes, n: Bytes, aad: Bytes, pt: Bytes):
  (ct, tag) = AES_GCM.encrypt(k, n, aad, pt)
  dec = AES_GCM.decrypt(k, n, aad, ct, tag)
  h = SHA256(ct || tag)
  return (dec == pt, len(ct), h, declassify(tag))
entry(hex"{k16}", hex"{nonce}", hex"{aad}", hex"{pt}")
"#
            )
        }
        1 => {
            let k32 = rng.hex_bytes(32);
            format!(
                r#"fn entry(k: Bytes, n: Bytes, aad: Bytes, pt: Bytes):
  (ct, tag) = ChaCha20_Poly1305.encrypt(k, n, aad, pt)
  dec = ChaCha20_Poly1305.decrypt(k, n, aad, ct, tag)
  h = BLAKE3(ct || tag)
  return (dec == pt, len(ct), h, declassify(len(h)))
entry(hex"{k32}", hex"{nonce}", hex"{aad}", hex"{pt}")
"#
            )
        }
        2 => {
            let xlen = rng.range_u64(1, 17) as usize;
            let a = rng.hex_bytes(xlen);
            let b = rng.hex_bytes(xlen);
            format!(
                r#"fn entry(a: Bytes, b: Bytes):
  x = xor_bytes(a, b)
  return (x, SHA256(x), BLAKE3(a || b), declassify(x))
entry(hex"{a}", hex"{b}")
"#
            )
        }
        3 => {
            let v = rng.range_i64(-1000, 1000);
            format!(
                r#"fn entry(x: Int):
  return (declassify(x), SHA256(str(x)), BLAKE3(str(x)))
entry({v})
"#
            )
        }
        _ => {
            let bad = rng.range_u64(0, 100);
            format!(
                r#"fn expect_int(x: Int) -> Int:
  return declassify(x)
fn entry(n: Int):
  return if (n % 2) == 0 then expect_int(n) else expect_int("oops")
entry({bad})
"#
            )
        }
    }
}

#[test]
fn w7_ast_vm_differential_fuzz_1000_cases() {
    let mut rng = XorShift64::new(0xD1FF_F022_2027_07A1);
    let total_cases = 1_000usize;
    let mut ok_count = 0usize;
    let mut err_count = 0usize;

    for case_idx in 0..total_cases {
        let src = match case_idx % 12 {
            0 => gen_int_arith(&mut rng),
            1 => gen_float_arith(&mut rng),
            2 => gen_modint_arith(&mut rng),
            3 => gen_gf_and_matrix_ops(&mut rng),
            4 => gen_bitwise_and_byte(&mut rng),
            5 => gen_exact_bits(&mut rng),
            6 => gen_range_ops(&mut rng),
            7 => gen_struct_ops(&mut rng),
            8 => gen_enum_match(&mut rng),
            9 => gen_list_map_and_slice(&mut rng),
            10 => gen_closure_and_args(&mut rng),
            _ => {
                if (case_idx / 12) % 2 == 0 {
                    gen_control_flow(&mut rng)
                } else {
                    gen_stdlib_calls(&mut rng)
                }
            }
        };

        let ast = parse(&src).unwrap_or_else(|errs| {
            panic!("[fuzz case {case_idx}] parse failed: {errs:?}\nsrc:\n{src}")
        });
        let ast_res = roast_file_ast_only(&ast, EvalOptions::default());
        let vm_res = roast_file(&ast, vm_strict_opts());

        match (ast_res, vm_res) {
            (Ok(ast_rep), Ok(vm_rep)) => {
                assert_eq!(
                    vm_rep.last_value, ast_rep.last_value,
                    "[fuzz case {case_idx}] Ok value mismatch\nvm={:?}\nast={:?}\nsrc:\n{src}",
                    vm_rep.last_value, ast_rep.last_value
                );
                assert_eq!(
                    vm_rep.prints, ast_rep.prints,
                    "[fuzz case {case_idx}] prints mismatch\nsrc:\n{src}"
                );
                ok_count += 1;
            }
            (Err(ast_err), Err(vm_err)) => {
                assert!(
                    !vm_err.contains("VM strict mode:"),
                    "[fuzz case {case_idx}] VM rejected compilation instead of matching runtime error\nvm_err={vm_err}\nast_err={ast_err}\nsrc:\n{src}"
                );
                err_count += 1;
            }
            (Ok(ast_rep), Err(vm_err)) => {
                panic!(
                    "[fuzz case {case_idx}] parity mismatch: AST Ok({:?}) vs VM Err({vm_err})\nsrc:\n{src}",
                    ast_rep.last_value
                );
            }
            (Err(ast_err), Ok(vm_rep)) => {
                panic!(
                    "[fuzz case {case_idx}] parity mismatch: AST Err({ast_err}) vs VM Ok({:?})\nsrc:\n{src}",
                    vm_rep.last_value
                );
            }
        }
    }

    assert_eq!(ok_count + err_count, total_cases);
    assert!(ok_count > 500, "expected mostly Ok cases, got ok={ok_count}, err={err_count}");
    assert!(err_count > 50, "expected substantial Err coverage, got ok={ok_count}, err={err_count}");
}
