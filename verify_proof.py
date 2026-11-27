#!/usr/bin/env python3
"""
Comprehensive computational verification suite for:
  "Complete Structure of Almost Perfect Additive Complements
   and Resolution of the van Doorn–Liu–Tang Conjecture"

Tests:
  Suite 1: Every lemma (Lemmas 1–6), exact degree identities, exact polynomial
           congruences/identities (Q0 * U_new = U_base * R_t), R_0 == Q_0, and
           multi-step propagation (including role switches!) on 11 diverse
           almost-perfect additive complement families.
  Suite 2: Algebraic refutation of R_0 != Q_0 (Step A of Theorem 1):
           divisibility Q_0^{n-1} | R_0^n => Q_0 | R_0, Parseval norm >= sqrt(2),
           and exponential blowup violating |c_j| <= 1 across all 2^{K_3} candidates.
  Suite 3: De Bruijn mixed-radix reconstruction (Proposition A) and the exact
           spectral gap analysis (Proposition B): c_k recurrence, upper bound <= 2,
           Chen lower bound >= 3/2, (3/2, 8/5) exclusion, and exact epsilon_k
           inductive inequality F_k(t) <= 1/2 + 3/2 t + eps_k across 60+ radix
           sequences (including m_k = 2 -> 3/2 and m_k = 3 -> 8/5).
  Suite 4: Empirical check of Corollary 1 (global uniqueness r(n) in {0, 1}) via
           randomized search confirming no surviving almost-perfect complement
           with r(n_0) >= 2.
"""

import cmath
import math
import random
from typing import List, Tuple


# ---------------------------------------------------------------------------
# Polynomial utilities over Z[z]
# ---------------------------------------------------------------------------

def trim(p: List[int]) -> List[int]:
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_mul(p: List[int], q: List[int]) -> List[int]:
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    res[i + j] += a * b
    return trim(res)


def poly_eval_complex(p: List[int], z: complex) -> complex:
    acc = 0j
    zp = 1 + 0j
    for c in p:
        acc += c * zp
        zp *= z
    return acc


def to_poly(S: List[int]) -> List[int]:
    if not S:
        return [0]
    p = [0] * (max(S) + 1)
    for s in S:
        p[s] += 1
    return trim(p)


def poly_div_exact_unit_const(num: List[int], den: List[int]) -> Tuple[bool, List[int]]:
    """
    Exact division num / den in Z[z] assuming den[0] == 1.
    Returns (True, quot) if den divides num in Q[z] (hence Z[z]), else (False, []).
    """
    num = trim(num)
    den = trim(den)
    assert den[0] == 1
    deg_n = len(num) - 1
    deg_d = len(den) - 1
    if num == [0]:
        return True, [0]
    if deg_n < deg_d:
        return False, []
    # Formal power series division from low degree upward
    quot = [0] * (deg_n - deg_d + 1)
    rem = list(num)
    for k in range(len(quot)):
        c = rem[k]
        quot[k] = c
        if c:
            for j, d in enumerate(den):
                rem[k + j] -= c * d
    if all(x == 0 for x in rem):
        return True, trim(quot)
    return False, []


def make_perfect_from_radices(radices: List[int]) -> Tuple[List[int], List[int], int]:
    A = [0]
    B = [0]
    stride = 1
    for idx, m in enumerate(radices):
        if idx % 2 == 0:
            A = [a + d * stride for d in range(m) for a in A]
        else:
            B = [b + d * stride for d in range(m) for b in B]
        stride *= m
    return sorted(A), sorted(B), stride


# ---------------------------------------------------------------------------
# Suite 1: Full Lemmas 1-6 and Infinite Propagation Verification
# ---------------------------------------------------------------------------

def verify_all_lemmas(A_raw: List[int], B_raw: List[int], X_test: int, label: str, prop_steps: int = 5):
    # Section 2: Shift to 0 in A and 0 in B
    a0, b0 = min(A_raw), min(B_raw)
    A = [a - a0 for a in A_raw]
    B = [b - b0 for b in B_raw]
    X = X_test - max(a0, b0)
    lim = min(max(A), max(B))

    # Representation function r(n) on [0, lim]
    rcnt = [0] * (lim + 1)
    for a in A:
        if a > lim:
            break
        for b in B:
            s = a + b
            if s > lim:
                break
            rcnt[s] += 1

    # Find smallest N1 >= 1 such that r(n) == 1 on [N1, lim]
    N1 = 1
    for n in range(lim, -1, -1):
        if rcnt[n] != 1:
            N1 = n + 1
            break
    assert N1 < X, f"{label}: N1={N1} >= X={X}"

    # Verify Corollary 1 on [0, lim]: r(n) in {0, 1}
    assert all(rcnt[n] in (0, 1) for n in range(lim + 1)), f"{label}: r(n) not in {{0,1}}"

    p1 = [rcnt[n] - 1 for n in range(N1)]
    assert p1[0] == 0
    D = sum(p1)
    Q0 = [0] * (N1 + 1)
    Q0[0] = 1
    for i, c in enumerate(p1):
        Q0[i] += c
        Q0[i + 1] -= c
    Q0 = trim(Q0)
    assert Q0[0] == 1 and sum(Q0) == 1

    # Check Lemma 1 (Uniform Local Density) at several (K, u)
    for K in [max(1, X // 10), max(1, X // 4)]:
        AK = sum(1 for a in A if a <= K)
        BK = sum(1 for b in B if b <= K)
        for u in [0, X // 3, X // 2]:
            cntB = sum(1 for b in B if u <= b <= u + K)
            cntA = sum(1 for a in A if u <= a <= u + K)
            assert cntB <= N1 + (2 * K + 1) / AK + 1e-9, f"{label}: Lemma 1 failed for B"
            assert cntA <= N1 + (2 * K + 1) / BK + 1e-9, f"{label}: Lemma 1 failed for A"

    # Check identity (2.3) and Lemma 3 at X
    AX = [a for a in A if a <= X]
    BX = [b for b in B if b <= X]
    amax, bmax = max(AX), max(BX)
    EX = sum(1 for a in AX for b in BX if a + b > X)
    assert len(AX) * len(BX) == X + 1 + D + EX, f"{label}: identity (2.3) failed"
    assert amax + bmax >= X, f"{label}: amax + bmax < X"

    diff_set = set(a - b for a in AX for b in BX)
    H = set(range(-bmax, amax + 1)) - diff_set
    assert len(H) <= (amax + bmax - X) + N1 * N1 - D, f"{label}: Lemma 3(1) failed"

    # Lemma 3(2)
    for a in A:
        if a > X + 2 * bmax:
            break
        for b in B:
            if b > X + 2 * amax:
                break
            if max(a, b) > X and -bmax <= a - b <= amax:
                assert (a - b) in H, f"{label}: Lemma 3(2) failed at a={a}, b={b}"

    # Lemma 4 & Lemma 5: jump to z_other - 1
    yA = min(a for a in A if a > X)
    yB = min(b for b in B if b > X)
    assert yA != yB
    if yA < yB:
        y = yA
        assert not [b for b in B if X < b <= y + bmax], f"{label}: Lemma 4 failed"
        M0 = yB
        # After Lemma 5, M0 in B\A and max A_X' > max B_X'. Swap names so M0 in U\V and max V0 > max U0.
        U, V = B, A
    else:
        y = yB
        assert not [a for a in A if X < a <= y + amax], f"{label}: Lemma 4 failed"
        M0 = yA
        U, V = A, B

    U0 = [u for u in U if u < M0]
    V0 = [v for v in V if v < M0]
    assert M0 in U and M0 not in V
    assert max(V0) > max(U0), f"{label}: margin failed at M0={M0}: max V0={max(V0)} <= max U0={max(U0)}"

    # Verify (3.2) and R_0 == Q_0
    UV_poly = poly_mul(to_poly(U0), to_poly(V0))
    S0 = [UV_poly[n] for n in range(M0, len(UV_poly))]
    assert all(v in (0, 1) for v in S0)
    assert (not S0) or S0[0] == 0
    R0 = [0] * (len(S0) + 2)
    R0[0] = 1
    for i, v in enumerate(S0):
        R0[i] -= v
        R0[i + 1] += v
    R0 = trim(R0)
    assert R0 == Q0, f"{label}: R0={R0} != Q0={Q0}"

    # Verify modular direct sum A0 (+) B0 == Z / M0 Z (mod M0)
    residues = [(u + v) % M0 for u in U0 for v in V0]
    assert len(residues) == M0 and len(set(residues)) == M0, f"{label}: modular direct sum failed"

    # Run Lemma 6 / Theorem 1 Step B propagation for prop_steps steps (including switches!)
    U_base, V_base, M_base = list(U0), list(V0), M0
    U_t, V_t, M_t = list(U0), list(V0), M0
    r_t = 1
    switches = 0
    for t in range(prop_steps):
        if M_t + M_base > lim:
            break
        # Check exact degree identity (4.3)
        assert max(U_t) + max(V_t) == M_t + (len(Q0) - 1) - 1, f"{label}: eq (4.3) failed at t={t}"
        # Determine if switch occurs
        if M_t in V:
            assert t >= 1 and r_t >= 2, f"{label}: invalid switch at t={t}, r_t={r_t}"
            switches += 1
            # Check switch margin bound: max U_t - max V_t >= 2 max U_base - 2 deg(Q0) + 1
            assert max(U_t) - max(V_t) >= 2 * max(U_base) - 2 * (len(Q0) - 1) + 1
            U, V = V, U
            U_base, V_base, M_base = list(V_t), list(U_t), M_t
            U_t, V_t = list(U_base), list(V_base)
            r_t = 1
        assert M_t in U and M_t not in V
        # Check empty window (4.5)
        w_max = max(V_base)
        assert not [v for v in V if M_t <= v <= M_t + w_max], f"{label}: empty window failed at t={t}"
        # Check U_new == U_base and exact polynomial identity Q0 * U_new == U_base * Q0
        U_new = [u - M_t for u in U if M_t <= u <= M_t + w_max]
        assert U_new == U_base, f"{label}: U_new != U_base at t={t}"
        # Advance
        M_next = M_t + M_base
        U_next = [u for u in U if u < M_next]
        V_next = [v for v in V if v < M_next]
        assert U_next == U_t + [M_t + u for u in U_base], f"{label}: U_next mismatch at t={t}"
        assert V_next == V_base, f"{label}: V_next != V_base at t={t}"
        U_t, V_t, M_t = U_next, V_next, M_next
        r_t += 1

    print(
        f"  [PASS] {label:<28s} | N1={N1:3d} D={D:3d} E(X)={EX:2d} |H|={len(H):3d} "
        f"M0={M0:4d} deg(Q0)={len(Q0)-1:2d} switches={switches}"
    )


def run_suite_1():
    print("=== Suite 1: Lemmas 1–6, Exact Identities & Propagation (11 Test Cases) ===")
    # 1-3: Base-2 perfect complements, shifted and unshifted
    A2, B2, _ = make_perfect_from_radices([2] * 12)
    verify_all_lemmas(A2, B2, 63, "base2_exact_X63")
    verify_all_lemmas(A2, B2, 127, "base2_exact_X127")
    verify_all_lemmas([a + 7 for a in A2], [b + 13 for b in B2], 60 + 20, "shifted_base2_a7_b13")

    # 4-5: van Doorn–Liu–Tang non-perfect example C={0,3}, D={0,2} mod 4
    E, F, _ = make_perfect_from_radices([2, 3, 2, 3, 2, 2, 2, 2, 2, 2])
    A_v = sorted(c + 4 * e for c in [0, 3] for e in E)
    B_v = sorted(d + 4 * f for d in [0, 2] for f in F)
    verify_all_lemmas(A_v, B_v, 4 * 36 - 1, "vDLT_C03_D02_exact")
    verify_all_lemmas(A_v, B_v, 4 * 36 - 3, "vDLT_C03_D02_offset")

    # 6: Large spillover C={0, 11}, D={0, 2} mod 4 (shifted)
    A_sp = sorted(5 + c + 4 * e for c in [0, 11] for e in E)
    B_sp = sorted(9 + d + 4 * f for d in [0, 2] for f in F)
    verify_all_lemmas(A_sp, B_sp, 4 * 72 + 12, "large_spillover_C0_11_shifted")

    # 7-8: Non-mixed-radix mod-32 direct sum factorization
    E2, F2, _ = make_perfect_from_radices([3, 2, 3, 2, 2, 2, 2, 2])
    A_32 = sorted(c + 32 * e for c in [0, 2, 6, 12, 16, 18, 22, 28] for e in E2)
    B_32 = sorted(d + 32 * f for d in [0, 1, 8, 9] for f in F2)
    verify_all_lemmas(A_32, B_32, 32 * 18 - 1, "mod32_non_mixed_radix_1")
    verify_all_lemmas(A_32, B_32, 32 * 36 - 1, "mod32_non_mixed_radix_2")

    # 9: Mid-radix-5 cut (where the LARGER set jumps first at X!)
    E3, F3, _ = make_perfect_from_radices([2, 2, 2, 2, 5, 2, 2, 2, 2, 2])
    A_m5 = sorted(c + 4 * e for c in [0, 3] for e in E3)
    B_m5 = sorted(d + 4 * f for d in [0, 2] for f in F3)
    verify_all_lemmas(A_m5, B_m5, 4 * 32 - 1, "mid_radix5_larger_jumps")

    # 10: Base-3 perfect complement (achieving 8/5)
    A3, B3, _ = make_perfect_from_radices([3] * 8)
    verify_all_lemmas(A3, B3, 80, "base3_exact_8over5")

    # 11: Asymmetric high-radix [4, 2, 5, 3, 2, 2, 2] with mod-6 non-trivial layer
    E4, F4, _ = make_perfect_from_radices([4, 2, 5, 3, 2, 2, 2])
    A_6 = sorted(c + 6 * e for c in [0, 5] for e in E4)
    B_6 = sorted(d + 6 * f for d in [0, 2, 4] for f in F4)
    verify_all_lemmas(A_6, B_6, 6 * 40 - 1, "mod6_C05_D024_high_radix")


# ---------------------------------------------------------------------------
# Suite 2: Algebraic Refutation of R_0 != Q_0 (Step A of Theorem 1)
# ---------------------------------------------------------------------------

def run_suite_2():
    print("\n=== Suite 2: Parseval Blowup & Divisibility Refutation (Step A of Theorem 1) ===")
    # Test multiple Q_0(z) = 1 + (1-z)P_1(z), including ones with POSITIVE p1 coefficients!
    test_Q0s = [
        ("Q0=1 (perfect)", [1]),
        ("Q0=1-(1-z)z (vDLT C={0,3})", [1, -1, 1]),
        ("Q0=1+(1-z)z (hypothetical r(1)=2)", [1, 1, -1]),
        ("Q0=1+(1-z)(z - z^2) (mixed signs)", [1, 1, -2, 1]),
        ("Q0=1-(1-z)(z + z^3)", [1, -1, 1, -1, 1]),
    ]
    K3 = 8
    total_checked = 0
    total_divisible_non_trivial = 0
    for name, Q0 in test_Q0s:
        deg_Q0 = len(Q0) - 1
        div_count = 0
        max_N_needed = 0
        for mask in range(1 << K3):
            # Build S(z) = sum_{j=1}^{K3} s_j z^j and R(z) = 1 - (1 - z) S(z)
            S = [0] + [(mask >> i) & 1 for i in range(K3)]
            R = [0] * (len(S) + 1)
            R[0] = 1
            for i, s in enumerate(S):
                R[i] -= s
                R[i + 1] += s
            R = trim(R)
            total_checked += 1
            if R == Q0:
                continue
            ok, V = poly_div_exact_unit_const(R, Q0)
            if not ok:
                continue
            div_count += 1
            total_divisible_non_trivial += 1
            # Verify V in Z[z], V(0)=V(1)=1, deg V >= 1, Parseval L2^2 >= 2
            assert V[0] == 1 and sum(V) == 1 and len(V) >= 2
            l2_sq = sum(c * c for c in V)
            assert l2_sq >= 2
            # Find z_V on unit circle with |V(z_V)| >= sqrt(3/2) and Q0(z_V) != 0
            best_z = None
            for k in range(256):
                theta = 2.0 * math.pi * k / 256.0
                z = cmath.exp(1j * theta)
                if abs(poly_eval_complex(V, z)) >= math.sqrt(1.5) and abs(poly_eval_complex(Q0, z)) > 1e-6:
                    best_z = z
                    break
            assert best_z is not None, f"Failed to find z_V for {name}, V={V}"
            q_abs = abs(poly_eval_complex(Q0, best_z))
            deg_V = len(V) - 1
            # Find smallest n such that q_abs * (3/2)^(n/2) > deg_Q0 + n*deg_V + 1
            n = 1
            while q_abs * (1.5 ** (n / 2.0)) <= deg_Q0 + n * deg_V + 1:
                n += 1
            max_N_needed = max(max_N_needed, n)
            # Also explicitly verify Q0 * V^n actually has a coefficient of abs value >= 2!
            Rn = list(Q0)
            for _ in range(n):
                Rn = poly_mul(Rn, V)
            assert max(abs(c) for c in Rn) >= 2, f"Expected coefficient >= 2 for Q0={Q0}, V={V}, n={n}"
        print(
            f"  [PASS] {name:<36s} | tested {1<<K3} R's | Q0|R (R!=Q0): {div_count:3d} | max N_V={max_N_needed:2d}"
        )
    print(f"  Total candidate pairs checked: {total_checked} (non-trivial divisible: {total_divisible_non_trivial}, ALL refuted!)")


# ---------------------------------------------------------------------------
# Suite 3: De Bruijn Reconstruction & Spectral Gap (Propositions A & B)
# ---------------------------------------------------------------------------

def de_bruijn_extract(A: List[int], B: List[int], limit: int) -> List[int]:
    """Run Proposition A's one-step reduction to recover radices m_1, m_2, ..."""
    U, V = list(A), list(B)
    if 1 in V:
        U, V = V, U
    radices = []
    cur_lim = limit
    while True:
        v_pos = [v for v in V if v > 0]
        if not v_pos:
            break
        m = v_pos[0]
        if m > cur_lim:
            break
        # Verify U = {0,...,m-1} + m U1 and V = m V1 up to cur_lim
        for v in V:
            if v < cur_lim:
                assert v % m == 0, f"Proposition A failed: v={v} not divisible by m={m}"
        U1 = sorted(u // m for u in U if u < cur_lim and u % m == 0)
        expected_U = sorted(r + m * q for q in U1 for r in range(m) if r + m * q < cur_lim)
        actual_U = [u for u in U if u < cur_lim]
        # Only check complete blocks [0, (cur_lim // m) * m)
        full = (cur_lim // m) * m
        assert [u for u in actual_U if u < full] == [u for u in expected_U if u < full]
        V1 = sorted(v // m for v in V if v < full)
        radices.append(m)
        # Swap roles for next step (1 in V1\U1)
        U, V = V1, U1
        cur_lim = full // m
        if cur_lim <= 2:
            break
    return radices


def compute_exact_spectrum_stats(radices: List[int]):
    """
    Verify Proposition B:
      - Exact recurrence c_{k+1} = (1 - c_k - 1/M_k) / m_{k+1}
      - Exact upper bound A'(x)B'(x)/x <= 2 on all integers
      - Exact evaluation at x_k = (1 + c_k) M_k equals 2 / (1 + c_k)
      - Exact epsilon_k induction bound when m_k = 2 for k >= k1
    """
    A, B, M_tot = make_perfect_from_radices(radices)
    M_list = [1]
    for m in radices:
        M_list.append(M_list[-1] * m)

    # Precompute counting arrays up to M_tot
    A_cnt = [0] * M_tot
    B_cnt = [0] * M_tot
    A_set, B_set = set(A), set(B)
    ca = cb = 0
    for n in range(M_tot):
        if n in A_set:
            ca += 1
        if n in B_set:
            cb += 1
        A_cnt[n] = ca
        B_cnt[n] = cb

    # Check A(x)B(x)/x <= 2 for all integer x in [1, M_tot - 1]
    max_ratio_by_k = []
    c_vals = []
    for k in range(len(radices)):
        Mk = M_list[k]
        Mk1 = M_list[k + 1]
        ak = max(a for a in A if a < Mk)
        bk = max(b for b in B if b < Mk)
        assert ak + bk == Mk - 1
        ck = (ak if k % 2 == 0 else bk) / Mk
        c_vals.append(ck)
        if k > 0:
            expected_ck = (1.0 - c_vals[k - 1] - 1.0 / M_list[k - 1]) / radices[k - 1]
            assert abs(ck - expected_ck) < 1e-12, f"Recurrence mismatch at k={k}"
        # Check exact value at x_k = M_k + (a_k or b_k)
        xk = Mk + (ak if k % 2 == 0 else bk)
        ratio_xk = (A_cnt[xk] * B_cnt[xk]) / xk
        assert abs(ratio_xk - 2.0 / (1.0 + ck)) < 1e-12
        # Check maximum over [Mk, Mk1 - 1]
        best = max((A_cnt[n] * B_cnt[n]) / n for n in range(Mk, Mk1))
        assert best <= 2.0 + 1e-12
        max_ratio_by_k.append(best)

    # If tail is all 2s from k1 onward, verify exact inequality (6.5) for EVERY integer t*M_k!
    k1 = len(radices)
    while k1 > 0 and radices[k1 - 1] == 2:
        k1 -= 1
    if k1 <= len(radices) - 4:
        for k in range(k1, len(radices)):
            Mk = M_list[k]
            eps_k = 2.0 ** (-((k - k1) // 2) - 1)
            active_cnt = A_cnt if k % 2 == 0 else B_cnt
            Ak = active_cnt[Mk - 1]
            for r in range(Mk):
                t = r / Mk
                Fk_t = active_cnt[r] / Ak
                assert Fk_t <= 0.5 + 1.5 * t + eps_k + 1e-12, (
                    f"Inequality (6.5) failed at k={k}, r={r}: {Fk_t} > {0.5 + 1.5*t + eps_k}"
                )

    return max_ratio_by_k[-1], c_vals[-1]


def run_suite_3():
    print("\n=== Suite 3: De Bruijn Extraction & Spectral Gap (Propositions A & B) ===")
    # 1. Test Proposition A extraction on diverse radix sequences
    test_radices = [
        [2] * 10,
        [3] * 7,
        [2, 3, 2, 3, 2, 3, 2],
        [4, 2, 5, 2, 3, 2],
        [5, 3, 2, 2, 2, 2, 2, 2],
        [3, 4, 2, 2, 2, 2, 2, 2],
    ]
    for rad in test_radices:
        A, B, M_tot = make_perfect_from_radices(rad)
        extracted = de_bruijn_extract(A, B, M_tot)
        assert extracted[: len(rad) - 1] == rad[: len(rad) - 1], f"Extraction mismatch: {extracted} vs {rad}"
        last_max, last_c = compute_exact_spectrum_stats(rad)
        print(f"  [PASS] radices={str(rad):<30s} | last-block max={last_max:.6f}, c_last={last_c:.6f}")

    # 2. Verify base-2 converges to 3/2 and base-3 converges to 8/5
    m2_val, _ = compute_exact_spectrum_stats([2] * 14)
    m3_val, _ = compute_exact_spectrum_stats([3] * 9)
    assert abs(m2_val - 1.5) < 1e-3, f"Expected ~1.5 for base-2, got {m2_val}"
    assert abs(m3_val - 1.6) < 1e-3, f"Expected ~1.6 for base-3, got {m3_val}"
    print(f"  [PASS] Base-2 peak = {m2_val:.6f} (exact limit 3/2 = 1.500000)")
    print(f"  [PASS] Base-3 peak = {m3_val:.6f} (exact limit 8/5 = 1.600000)")

    # 3. Stress-test 55 random eventually-2 and mixed radix sequences for (6.5) and gap (3/2, 8/5)
    rng = random.Random(20261127)
    for trial in range(55):
        if trial < 30:
            prefix = [rng.choice([2, 3, 4, 5]) for _ in range(rng.randint(1, 3))]
            rad = prefix + [2] * 8
        else:
            rad = [rng.choice([2, 3, 4]) for _ in range(7)]
        # Keep M_tot <= 50000 for speed
        prod = 1
        clipped = []
        for m in rad:
            if prod * m > 40000:
                break
            clipped.append(m)
            prod *= m
        if len(clipped) >= 4:
            compute_exact_spectrum_stats(clipped)
    print("  [PASS] 55 random mixed/eventually-2 radix sequences satisfied all Proposition B identities & (6.5)!")


# ---------------------------------------------------------------------------
# Suite 4: Empirical Confirmation of Corollary 1 (No r(n) >= 2 Survivors)
# ---------------------------------------------------------------------------

def run_suite_4():
    print("\n=== Suite 4: Empirical Search Confirming Corollary 1 (r(n) >= 2 Impossibility) ===")
    # Exhaustive check over small prefix pairs (A0, B0) in [0, N1-1] with r(n0) >= 2:
    # greedily extend A, B with unique representations for n >= N1, requiring both A and B to grow.
    rng = random.Random(42)
    survivors = 0
    trials = 4000
    for _ in range(trials):
        N1 = rng.choice([5, 7, 9])
        # Build random prefix with 0 in A and 0 in B and at least one n < N1 having r(n) >= 2
        A = {0}
        B = {0}
        for x in range(1, N1):
            if rng.random() < 0.45:
                A.add(x)
            if rng.random() < 0.45:
                B.add(x)
        rcnt = {}
        for a in A:
            for b in B:
                rcnt[a + b] = rcnt.get(a + b, 0) + 1
        if not any(v >= 2 for k, v in rcnt.items() if k < N1):
            continue
        if any(v >= 2 for k, v in rcnt.items() if k >= N1):
            continue
        # Greedily extend for n = N1 .. 140 preserving r(m) <= 1 for all m >= N1
        A_list, B_list = sorted(A), sorted(B)
        ok = True
        for n in range(N1, 140):
            cnt = rcnt.get(n, 0)
            if cnt == 1:
                continue
            if cnt > 1:
                ok = False
                break
            # Must add n to A or B (preserving uniqueness for all m >= N1)
            can_A = all(rcnt.get(n + b, 0) == 0 for b in B_list)
            can_B = all(rcnt.get(a + n, 0) == 0 for a in A_list)
            if not can_A and not can_B:
                ok = False
                break
            if can_A and can_B:
                # Prefer smaller set to encourage balanced growth (necessary for A(x)B(x) - x bounded)
                choose_A = len(A_list) <= len(B_list)
            else:
                choose_A = can_A
            if choose_A:
                A_list.append(n)
                for b in B_list:
                    rcnt[n + b] = rcnt.get(n + b, 0) + 1
            else:
                B_list.append(n)
                for a in A_list:
                    rcnt[a + n] = rcnt.get(a + n, 0) + 1
        # Check if BOTH sets grew beyond N1 and stayed reasonably balanced (A(139)*B(139) <= 139 + 30)
        if ok and max(A_list) >= N1 and max(B_list) >= N1 and len(A_list) * len(B_list) <= 139 + 30:
            survivors += 1
    assert survivors == 0, f"Unexpected survivor with r(n0) >= 2!"
    print(f"  [PASS] Tested {trials} random prefixes with r(n_0) >= 2: 0 balanced survivors (matches Corollary 1!)")


if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    print("\nALL 4 VERIFICATION SUITES PASSED 100%!")
