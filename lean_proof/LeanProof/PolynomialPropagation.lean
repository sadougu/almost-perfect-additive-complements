import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-!
# Polynomial Propagation, Switch Margin, and Zero-Defect Strong Induction

This file formally verifies the core algebraic and inductive engine of Lemma 6
(Steps 1, 3, and 5) and Theorem 1 Step B (zero-defect strong induction) from:
  "Complete Structure of Almost Perfect Additive Complements
   and Resolution of the van Doorn–Liu–Tang Conjecture".
-/

open Polynomial Finset BigOperators

namespace AlmostPerfect

/-! ### 1. Exact Congruence Step (Lemma 6, Step 3, eq. (4.6)) -/

/-- Lemma 6 Step 3: from $(U_{\mathrm{new}} - U_{\mathrm{base}}) V_{\mathrm{base}} \equiv -(P_1 + S_t) \pmod{X^{w+1}}$
and $(1 - X) U_{\mathrm{base}} V_{\mathrm{base}} = Q_0 - X^{M_{\mathrm{base}}} R_{\mathrm{base}}$
with $M_{\mathrm{base}} \ge w + 1$, we deduce $Q_0 U_{\mathrm{new}} \equiv U_{\mathrm{base}} R_t \pmod{X^{w+1}}$. -/
theorem congruence_step {Unew Ubase Vbase P1 St Rbase : ℤ[X]} {w Mbase : ℕ}
    (hM : w + 1 ≤ Mbase)
    (hBase : (1 - X) * (Ubase * Vbase) = (1 + (1 - X) * P1) - X ^ Mbase * Rbase)
    (hCong : X ^ (w + 1) ∣ (Unew - Ubase) * Vbase - (-P1 - St)) :
    X ^ (w + 1) ∣ (1 + (1 - X) * P1) * Unew - Ubase * (1 - (1 - X) * St) := by
  set Q0 : ℤ[X] := 1 + (1 - X) * P1
  set Rt : ℤ[X] := 1 - (1 - X) * St
  rcases hCong with ⟨G, hG⟩
  have hX_dvd : (X : ℤ[X]) ^ (w + 1) ∣ (X : ℤ[X]) ^ Mbase := pow_dvd_pow (X : ℤ[X]) hM
  rcases hX_dvd with ⟨H, hH⟩
  refine ⟨(1 - X) * Ubase * G + H * Rbase * (Unew - Ubase), ?_⟩
  have h1 : (Unew - Ubase) * Vbase = (-P1 - St) + X ^ (w + 1) * G := by
    linear_combination hG
  have h2 : (1 - X) * Ubase * ((Unew - Ubase) * Vbase) =
      (1 - X) * Ubase * (-P1 - St) + X ^ (w + 1) * ((1 - X) * Ubase * G) := by
    rw [h1]; ring
  have h3 : (1 - X) * Ubase * ((Unew - Ubase) * Vbase) =
      ((1 - X) * (Ubase * Vbase)) * (Unew - Ubase) := by ring
  rw [h3, hBase, hH] at h2
  have h4 : (1 - X) * Ubase * (-P1 - St) = Ubase * (Rt - Q0) := by
    simp only [Q0, Rt]; ring
  rw [h4] at h2
  linear_combination h2

/-! ### 2. Exact Step Advance (Lemma 6, Step 5, eq. (4.9)) -/

/-- If $Q_0(0) = 1$ and $X^M \mid Q_0 \cdot W$ in $\mathbb{Z}[X]$, then $X^M \mid W$ in $\mathbb{Z}[X]$. -/
lemma X_pow_dvd_of_unit_const_mul {Q0 W : ℤ[X]} (hQ0 : Q0.coeff 0 = 1) :
    ∀ M : ℕ, X ^ M ∣ Q0 * W → X ^ M ∣ W := by
  intro M
  induction M with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    have hk : X ^ k ∣ Q0 * W := dvd_trans (pow_dvd_pow X (Nat.le_succ k)) h
    rcases ih hk with ⟨W1, hW1⟩
    have hX : X ∣ Q0 * W1 := by
      rcases h with ⟨G, hG⟩
      refine ⟨G, ?_⟩
      have h1 : X ^ k * (Q0 * W1) = X ^ k * (X * G) := by
        calc X ^ k * (Q0 * W1) = Q0 * (X ^ k * W1) := by ring
          _ = Q0 * W := by rw [← hW1]
          _ = X ^ (k + 1) * G := hG
          _ = X ^ k * (X * G) := by rw [pow_succ]; ring
      exact mul_left_cancel₀ (pow_ne_zero k Polynomial.X_ne_zero) h1
    have h0 : (Q0 * W1).coeff 0 = 0 := by
      rcases hX with ⟨G, hG⟩
      rw [hG, Polynomial.coeff_X_mul_zero]
    rw [Polynomial.mul_coeff_zero, hQ0, one_mul] at h0
    have hX_W1 : X ∣ W1 := Polynomial.X_dvd_iff.mpr h0
    rcases hX_W1 with ⟨W2, hW2⟩
    refine ⟨W2, ?_⟩
    rw [hW1, hW2, pow_succ]
    ring

/-- Lemma 6 Step 5: exact propagation of $R_{t+1}$, telescoping to $M_{t+1} = M_t + M_{\mathrm{base}}$,
and preservation of $R_{t+1}(0) = R_{t+1}(1) = 1$ and $Q_0^{n_{t+1} - 1} R_{t+1} = R_0^{n_{t+1}}$. -/
theorem step_advance {Q0 R0 Rbase Rt Ubase Vbase Ut Unew : ℤ[X]}
    {Mbase Mt nbase nt : ℕ}
    (hQ0_0 : Q0.coeff 0 = 1)
    (hQ0_1 : Q0.eval 1 = 1)
    (hRb_0 : Rbase.coeff 0 = 1) (hRb_1 : Rbase.eval 1 = 1)
    (hRt_0 : Rt.coeff 0 = 1) (hRt_1 : Rt.eval 1 = 1)
    (hnbase : 1 ≤ nbase) (hnt : 1 ≤ nt)
    (hBase : (1 - X) * (Ubase * Vbase) = Q0 - X ^ Mbase * Rbase)
    (hCurr : (1 - X) * (Ut * Vbase) = Q0 - X ^ Mt * Rt)
    (hPowBase : Q0 ^ (nbase - 1) * Rbase = R0 ^ nbase)
    (hPowCurr : Q0 ^ (nt - 1) * Rt = R0 ^ nt)
    (hExact : Q0 * Unew = Ubase * Rt) :
    ∃ Rnext : ℤ[X],
      Q0 * Rnext = Rbase * Rt ∧
      (1 - X) * (Unew * Vbase) = Rt - X ^ Mbase * Rnext ∧
      (1 - X) * ((Ut + X ^ Mt * Unew) * Vbase) = Q0 - X ^ (Mt + Mbase) * Rnext ∧
      Rnext.coeff 0 = 1 ∧
      Rnext.eval 1 = 1 ∧
      Q0 ^ (nt + nbase - 1) * Rnext = R0 ^ (nt + nbase) := by
  set W : ℤ[X] := Rt - (1 - X) * (Unew * Vbase)
  have hQW : Q0 * W = X ^ Mbase * (Rbase * Rt) := by
    calc Q0 * W = Q0 * Rt - ((1 - X) * Vbase) * (Q0 * Unew) := by simp only [W]; ring
      _ = Q0 * Rt - ((1 - X) * Vbase) * (Ubase * Rt) := by rw [hExact]
      _ = Q0 * Rt - ((1 - X) * (Ubase * Vbase)) * Rt := by ring
      _ = Q0 * Rt - (Q0 - X ^ Mbase * Rbase) * Rt := by rw [hBase]
      _ = X ^ Mbase * (Rbase * Rt) := by ring
  have hX_dvd_W : X ^ Mbase ∣ W :=
    X_pow_dvd_of_unit_const_mul hQ0_0 Mbase ⟨Rbase * Rt, hQW⟩
  rcases hX_dvd_W with ⟨Rnext, hRnext⟩
  have hQR : Q0 * Rnext = Rbase * Rt := by
    have h1 : X ^ Mbase * (Q0 * Rnext) = X ^ Mbase * (Rbase * Rt) := by
      calc X ^ Mbase * (Q0 * Rnext) = Q0 * (X ^ Mbase * Rnext) := by ring
        _ = Q0 * W := by rw [← hRnext]
        _ = X ^ Mbase * (Rbase * Rt) := hQW
    exact mul_left_cancel₀ (pow_ne_zero Mbase Polynomial.X_ne_zero) h1
  have hStep : (1 - X) * (Unew * Vbase) = Rt - X ^ Mbase * Rnext := by
    linear_combination -hRnext
  have hTele : (1 - X) * ((Ut + X ^ Mt * Unew) * Vbase) = Q0 - X ^ (Mt + Mbase) * Rnext := by
    calc (1 - X) * ((Ut + X ^ Mt * Unew) * Vbase)
        = (1 - X) * (Ut * Vbase) + X ^ Mt * ((1 - X) * (Unew * Vbase)) := by ring
      _ = (Q0 - X ^ Mt * Rt) + X ^ Mt * (Rt - X ^ Mbase * Rnext) := by rw [hCurr, hStep]
      _ = Q0 - (X ^ Mt * X ^ Mbase) * Rnext := by ring
      _ = Q0 - X ^ (Mt + Mbase) * Rnext := by rw [pow_add]
  have hRn_0 : Rnext.coeff 0 = 1 := by
    have := congrArg (fun p : ℤ[X] => p.coeff 0) hQR
    simpa only [Polynomial.mul_coeff_zero, hQ0_0, hRb_0, hRt_0, one_mul] using this
  have hRn_1 : Rnext.eval 1 = 1 := by
    have := congrArg (Polynomial.eval (1 : ℤ)) hQR
    simpa only [Polynomial.eval_mul, hQ0_1, hRb_1, hRt_1, one_mul] using this
  have hPowNext : Q0 ^ (nt + nbase - 1) * Rnext = R0 ^ (nt + nbase) := by
    have hidx : (nt - 1) + (nbase - 1) + 1 = nt + nbase - 1 := by omega
    calc Q0 ^ (nt + nbase - 1) * Rnext
        = Q0 ^ ((nt - 1) + (nbase - 1) + 1) * Rnext := by rw [hidx]
      _ = (Q0 ^ (nt - 1) * Q0 ^ (nbase - 1)) * (Q0 * Rnext) := by
          rw [pow_succ, pow_add]; ring
      _ = (Q0 ^ (nt - 1) * Q0 ^ (nbase - 1)) * (Rbase * Rt) := by rw [hQR]
      _ = (Q0 ^ (nt - 1) * Rt) * (Q0 ^ (nbase - 1) * Rbase) := by ring
      _ = R0 ^ nt * R0 ^ nbase := by rw [hPowCurr, hPowBase]
      _ = R0 ^ (nt + nbase) := (pow_add R0 nt nbase).symm
  exact ⟨Rnext, hQR, hStep, hTele, hRn_0, hRn_1, hPowNext⟩

/-! ### 3. Exact Degree Formula and Switch Margin Guarantee (Lemma 6, Step 1, eqs. (4.3)–(4.4)) -/

lemma exact_degree_formula {Q0 R U V : ℤ[X]} {M : ℕ}
    (hU : U ≠ 0) (hV : V ≠ 0) (hR0 : R.coeff 0 = 1) (hM : Q0.natDegree < M)
    (hid : (1 - X) * (U * V) = Q0 - X ^ M * R) :
    U.natDegree + V.natDegree + 1 = M + R.natDegree := by
  have hR_ne : R ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at hR0
    exact zero_ne_one hR0
  have h1X_ne : (1 - X : ℤ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : ℤ[X] => p.coeff 0) h
    simp at this
  have h1X_deg : (1 - X : ℤ[X]).natDegree = 1 := by
    have hrew : (1 - X : ℤ[X]) = -X + 1 := by ring
    rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have hLHS : ((1 - X) * (U * V)).natDegree = U.natDegree + V.natDegree + 1 := by
    rw [Polynomial.natDegree_mul h1X_ne (mul_ne_zero hU hV),
        Polynomial.natDegree_mul hU hV, h1X_deg]
    omega
  have hXR_ne : X ^ M * R ≠ 0 := mul_ne_zero (pow_ne_zero M Polynomial.X_ne_zero) hR_ne
  have hXR_deg : (X ^ M * R).natDegree = M + R.natDegree := by
    rw [Polynomial.natDegree_mul (pow_ne_zero M Polynomial.X_ne_zero) hR_ne,
        Polynomial.natDegree_X_pow]
  have hRHS : (Q0 - X ^ M * R).natDegree = M + R.natDegree := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · rw [Polynomial.natDegree_neg, hXR_deg]
    · rw [Polynomial.natDegree_neg, hXR_deg]
      omega
  have := congrArg Polynomial.natDegree hid
  rw [hLHS, hRHS] at this
  exact this

/-- Lemma 6 Step 1: exact switch-margin guarantee
$\deg U_t - \deg V_t \ge 2 \deg U_{\mathrm{base}} - 2 D_t + 1$ whenever $M_t \ge 2 M_{\mathrm{base}}$. -/
theorem switch_margin_bound {Q0 Rbase Rt Ubase Vbase Ut : ℤ[X]} {Mbase Mt Dt : ℕ}
    (hUbase : Ubase ≠ 0) (hVbase : Vbase ≠ 0) (hUt : Ut ≠ 0)
    (hRb_0 : Rbase.coeff 0 = 1) (hRt_0 : Rt.coeff 0 = 1)
    (hMbase : Q0.natDegree < Mbase) (hMt : 2 * Mbase ≤ Mt)
    (hDegBase : Rbase.natDegree ≤ Dt)
    (hBase : (1 - X) * (Ubase * Vbase) = Q0 - X ^ Mbase * Rbase)
    (hCurr : (1 - X) * (Ut * Vbase) = Q0 - X ^ Mt * Rt) :
    (2 : ℤ) * (Ubase.natDegree : ℤ) - 2 * (Dt : ℤ) + 1 ≤
      (Ut.natDegree : ℤ) - (Vbase.natDegree : ℤ) := by
  have hdeg_base := exact_degree_formula hUbase hVbase hRb_0 hMbase hBase
  have hdeg_curr := exact_degree_formula hUt hVbase hRt_0 (by omega) hCurr
  omega

/-! ### 4. Zero-Defect Strong Induction (Theorem 1, Step B) -/

/-- Theorem 1 Step B: if $0 \in V_{\mathrm{base}}$ and the discrete convolution $(d * 1_{V_{\mathrm{base}}})(u) = 0$
for all $u \le w_{\max}$, then $d(u) = 0$ for all $u \le w_{\max}$. -/
theorem zero_defect_strong_induction (d : ℕ → ℤ) (Vbase : Finset ℕ) (h0 : 0 ∈ Vbase)
    (wmax : ℕ)
    (hconv : ∀ u ≤ wmax, ∑ v ∈ Vbase.filter (· ≤ u), d (u - v) = 0) :
    ∀ u ≤ wmax, d u = 0 := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu
    have hsum := hconv u hu
    have h0_mem : 0 ∈ Vbase.filter (· ≤ u) := Finset.mem_filter.mpr ⟨h0, Nat.zero_le u⟩
    rw [← Finset.add_sum_erase _ _ h0_mem] at hsum
    have herase_zero : ∑ v ∈ (Vbase.filter (· ≤ u)).erase 0, d (u - v) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hv_ne : v ≠ 0 := (Finset.mem_erase.mp hv).1
      have hv_le : v ≤ u := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
      have hlt : u - v < u := Nat.sub_lt (by omega) (by omega)
      exact ih (u - v) hlt (by omega)
    rw [herase_zero, add_zero, Nat.sub_zero] at hsum
    exact hsum

end AlmostPerfect
