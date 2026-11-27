import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
# Algebraic Rigidity for Almost Perfect Additive Complements

This file formally verifies Step A of Theorem 1 and its immediate algebraic consequences
(Global Uniqueness and Modular Direct Sum) from:
  "Complete Structure of Almost Perfect Additive Complements
   and Resolution of the van Doorn–Liu–Tang Conjecture".

All proofs are completely elementary and zero-`sorry`. In particular, instead of invoking
measure-theoretic integration for Parseval's identity on the unit circle, we prove a purely
algebraic discrete Parseval identity over $M$-th roots of unity and use finite pigeonhole.
-/

open Polynomial Finset BigOperators

namespace AlmostPerfect

/-! ### 1. Primitivity and UFD Divisibility ($Q_0^{n-1} \mid R_0^n \implies Q_0 \mid R_0$) -/

lemma isPrimitive_of_coeff_zero_eq_one {p : ℤ[X]} (hp : p.coeff 0 = 1) : p.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rcases hr with ⟨g, hg⟩
  have h0 : p.coeff 0 = r * g.coeff 0 := by
    simpa [Polynomial.coeff_C_mul] using congrArg (fun q : ℤ[X] => q.coeff 0) hg
  rw [hp] at h0
  exact isUnit_of_dvd_one ⟨g.coeff 0, h0⟩

lemma ne_zero_of_coeff_zero_eq_one {R : Type*} [Semiring R] [Nontrivial R]
    {p : R[X]} (hp : p.coeff 0 = 1) : p ≠ 0 := by
  intro h
  rw [h, Polynomial.coeff_zero] at hp
  exact zero_ne_one hp

lemma natDegree_pos_of_irreducible_field {K : Type*} [Field K] {p : K[X]}
    (hp : Irreducible p) : 1 ≤ p.natDegree := by
  by_contra h
  have hdeg : p.natDegree = 0 := by omega
  have hp0 : p ≠ 0 := hp.ne_zero
  have hC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc0 : p.coeff 0 ≠ 0 := by
    intro hc
    apply hp0
    rw [hC, hc, map_zero]
  have hunit : IsUnit p := by
    rw [hC]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  exact hp.not_isUnit hunit

lemma count_normalizedFactors_le_natDegree {K : Type*} [Field K] [DecidableEq K]
    {q p : K[X]} (hq : q ≠ 0) (hp : p ∈ UniqueFactorizationMonoid.normalizedFactors q) :
    Multiset.count p (UniqueFactorizationMonoid.normalizedFactors q) ≤ q.natDegree := by
  classical
  set e := Multiset.count p (UniqueFactorizationMonoid.normalizedFactors q)
  have hirr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
  have hpdeg : 1 ≤ p.natDegree := natDegree_pos_of_irreducible_field hirr
  have hrep : Multiset.replicate e p ≤ UniqueFactorizationMonoid.normalizedFactors q :=
    Multiset.le_iff_count.mpr (fun a => by
      by_cases ha : a = p
      · subst ha; simp [e]
      · simp [Multiset.count_replicate, Ne.symm ha])
  have hdvd_prod : p ^ e ∣ (UniqueFactorizationMonoid.normalizedFactors q).prod := by
    rw [← Multiset.prod_replicate]
    exact Multiset.prod_dvd_prod_of_le hrep
  have hassoc : Associated (UniqueFactorizationMonoid.normalizedFactors q).prod q :=
    UniqueFactorizationMonoid.prod_normalizedFactors hq
  have hdvd : p ^ e ∣ q := dvd_trans hdvd_prod hassoc.dvd
  have hdeg_le : (p ^ e).natDegree ≤ q.natDegree := Polynomial.natDegree_le_of_dvd hdvd hq
  rw [Polynomial.natDegree_pow] at hdeg_le
  nlinarith

/-- Over a field $K$, if $q, r \ne 0$, $n > \deg q$, and $q^{n-1} \mid r^n$, then $q \mid r$. -/
theorem dvd_of_pow_dvd_pow_succ_field {K : Type*} [Field K] [DecidableEq K]
    {q r : K[X]} (hq : q ≠ 0) (hr : r ≠ 0) {n : ℕ} (hn : q.natDegree < n)
    (hdvd : q ^ (n - 1) ∣ r ^ n) : q ∣ r := by
  classical
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hq hr,
      Multiset.le_iff_count]
  intro p
  by_cases hmem : p ∈ UniqueFactorizationMonoid.normalizedFactors q
  · have hqpow : q ^ (n - 1) ≠ 0 := pow_ne_zero _ hq
    have hrpow : r ^ n ≠ 0 := pow_ne_zero _ hr
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hqpow hrpow).mp hdvd
    have hcnt := Multiset.le_iff_count.mp hle p
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        Multiset.count_nsmul, Multiset.count_nsmul] at hcnt
    have he_le : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors q) ≤ q.natDegree :=
      count_normalizedFactors_le_natDegree hq hmem
    have he_lt : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors q) < n :=
      lt_of_le_of_lt he_le hn
    set e := Multiset.count p (UniqueFactorizationMonoid.normalizedFactors q)
    set f := Multiset.count p (UniqueFactorizationMonoid.normalizedFactors r)
    by_contra hlt
    push Not at hlt
    have h1 : f + 1 ≤ e := hlt
    have h2 : n * (f + 1) ≤ n * e := Nat.mul_le_mul_left n h1
    have h3 : (n - 1) * e + e = n * e := by
      have hn1 : 1 ≤ n := by omega
      calc (n - 1) * e + e = (n - 1 + 1) * e := by ring
        _ = n * e := by rw [Nat.sub_add_cancel hn1]
    nlinarith
  · rw [Multiset.count_eq_zero.mpr hmem]
    exact Nat.zero_le _

/-- Over $\mathbb{Z}[X]$, if $Q_0(0) = 1$, $R_0(0) = 1$, $n > \deg Q_0$, and $Q_0^{n-1} \mid R_0^n$,
then $Q_0 \mid R_0$ directly in $\mathbb{Z}[X]$. -/
theorem int_dvd_of_pow_dvd_pow_succ {Q0 R0 : ℤ[X]}
    (hQ0 : Q0.coeff 0 = 1) (hR0 : R0.coeff 0 = 1)
    {n : ℕ} (hn : Q0.natDegree < n) (hdvd : Q0 ^ (n - 1) ∣ R0 ^ n) : Q0 ∣ R0 := by
  have hprim : Q0.IsPrimitive := isPrimitive_of_coeff_zero_eq_one hQ0
  rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q0 R0 hprim]
  set f := Int.castRingHom ℚ
  have hQ0_ne : Q0.map f ≠ 0 := by
    apply ne_zero_of_coeff_zero_eq_one
    simp [f, hQ0]
  have hR0_ne : R0.map f ≠ 0 := by
    apply ne_zero_of_coeff_zero_eq_one
    simp [f, hR0]
  have hdeg : (Q0.map f).natDegree = Q0.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q0
  have hdvd_rat : (Q0.map f) ^ (n - 1) ∣ (R0.map f) ^ n := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k.map f, ?_⟩
    have := congrArg (Polynomial.map f) hk
    simpa [Polynomial.map_pow, Polynomial.map_mul] using this
  exact dvd_of_pow_dvd_pow_succ_field hQ0_ne hR0_ne (by omega) hdvd_rat

/-! ### 2. Discrete Parseval Identity on $M$-th Roots of Unity -/

/-- Primitive $M$-th root of unity $\zeta_M = e^{2\pi i / M} \in \mathbb{C}$. -/
noncomputable def zeta (M : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi / (M : ℝ) : ℝ) * Complex.I)

lemma norm_zeta (M : ℕ) : ‖zeta M‖ = 1 := by
  unfold zeta
  exact Complex.norm_exp_ofReal_mul_I _

lemma zeta_ne_zero (M : ℕ) : zeta M ≠ 0 :=
  Complex.exp_ne_zero _

lemma zeta_pow (M k : ℕ) :
    (zeta M) ^ k = Complex.exp (((k : ℝ) * (2 * Real.pi / (M : ℝ)) : ℝ) * Complex.I) := by
  unfold zeta
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

lemma zeta_pow_M {M : ℕ} (hM : 0 < M) : (zeta M) ^ M = 1 := by
  rw [zeta_pow]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  have hmul : (M : ℝ) * (2 * Real.pi / (M : ℝ)) = 2 * Real.pi := mul_div_cancel₀ _ hM0
  rw [hmul]
  push_cast
  exact Complex.exp_two_pi_mul_I

lemma conj_zeta (M : ℕ) : starRingEnd ℂ (zeta M) = (zeta M)⁻¹ := by
  unfold zeta
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma zeta_pow_inj {M : ℕ} {a b : ℕ} (ha : a < M) (hb : b < M)
    (heq : (zeta M) ^ a = (zeta M) ^ b) : a = b := by
  by_contra hne
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : Complex.exp ((((a : ℝ) - (b : ℝ)) * (2 * Real.pi / (M : ℝ))) * Complex.I) = 1 := by
    rw [sub_mul, sub_mul, Complex.exp_sub]
    have ha' : Complex.exp (((a : ℝ) * (2 * Real.pi / (M : ℝ)) : ℝ) * Complex.I) = (zeta M) ^ a :=
      (zeta_pow M a).symm
    have hb' : Complex.exp (((b : ℝ) * (2 * Real.pi / (M : ℝ)) : ℝ) * Complex.I) = (zeta M) ^ b :=
      (zeta_pow M b).symm
    push_cast at ha' hb' ⊢
    rw [ha', hb', heq, div_self (pow_ne_zero b (zeta_ne_zero M))]
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨m, hm⟩
  have hre : ((a : ℝ) - (b : ℝ)) * (2 * Real.pi / (M : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hm
    simpa [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] using this
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : ((a : ℝ) - (b : ℝ)) / (M : ℝ) = (m : ℝ) := by
    have hmul : (((a : ℝ) - (b : ℝ)) / (M : ℝ)) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) := by
      linarith [show ((a : ℝ) - (b : ℝ)) * (2 * Real.pi / (M : ℝ)) =
        (((a : ℝ) - (b : ℝ)) / (M : ℝ)) * (2 * Real.pi) by ring]
    exact mul_right_cancel₀ hpi hmul
  have hab : (a : ℝ) - (b : ℝ) = (m : ℝ) * (M : ℝ) := by
    exact (div_eq_iff hM0).mp hdiv
  have hab_int : (a : ℤ) - (b : ℤ) = m * (M : ℤ) := by
    exact_mod_cast hab
  have ha_lt : (a : ℤ) < (M : ℤ) := by exact_mod_cast ha
  have hb_lt : (b : ℤ) < (M : ℤ) := by exact_mod_cast hb
  have hm0 : m = 0 := by nlinarith
  rw [hm0, zero_mul] at hab_int
  have : a = b := by omega
  exact hne this

lemma sum_zeta_orthogonality {M j l : ℕ} (hj : j < M) (hl : l < M) :
    ∑ k ∈ Finset.range M, ((zeta M) ^ k) ^ j * starRingEnd ℂ (((zeta M) ^ k) ^ l) =
      if j = l then (M : ℂ) else 0 := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le j) hj
  have hterm : ∀ k : ℕ,
      ((zeta M) ^ k) ^ j * starRingEnd ℂ (((zeta M) ^ k) ^ l) =
        ((zeta M) ^ j * ((zeta M)⁻¹) ^ l) ^ k := by
    intro k
    rw [map_pow, map_pow, conj_zeta, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
        mul_comm k j, mul_comm k l]
  simp_rw [hterm]
  split_ifs with hjl
  · subst hjl
    have h1 : (zeta M) ^ j * ((zeta M)⁻¹) ^ j = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (zeta_ne_zero M), one_pow]
    rw [h1]
    simp
  · set w : ℂ := (zeta M) ^ j * ((zeta M)⁻¹) ^ l
    have hw_ne : w ≠ 1 := by
      intro hw1
      have heq : (zeta M) ^ j = (zeta M) ^ l := by
        have hinv : ((zeta M)⁻¹) ^ l = ((zeta M) ^ l)⁻¹ := inv_pow (zeta M) l
        have hmul : (zeta M) ^ j * ((zeta M) ^ l)⁻¹ = 1 := by simpa [w, hinv] using hw1
        exact (mul_inv_eq_one₀ (pow_ne_zero l (zeta_ne_zero M))).mp hmul
      exact hjl (zeta_pow_inj hj hl heq)
    rw [geom_sum_eq hw_ne]
    have hwM : w ^ M = 1 := by
      simp only [w, mul_pow, ← pow_mul, mul_comm j M, mul_comm l M]
      rw [pow_mul, pow_mul, zeta_pow_M hM, inv_pow, zeta_pow_M hM]
      simp
    rw [hwM, sub_self, zero_div]

/-- Purely algebraic discrete Parseval identity for $V \in \mathbb{Z}[X]$ over $M$-th roots of unity. -/
theorem discrete_parseval_int_poly (V : ℤ[X]) {M : ℕ} (hM : V.natDegree < M) :
    ∑ k ∈ Finset.range M, Complex.normSq (V.eval₂ (Int.castRingHom ℂ) ((zeta M) ^ k)) =
      (M : ℝ) * ∑ j ∈ Finset.range (V.natDegree + 1), ((V.coeff j : ℝ) ^ 2) := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm : ∀ k : ℕ,
      (Complex.normSq (V.eval₂ (Int.castRingHom ℂ) ((zeta M) ^ k)) : ℂ) =
        V.eval₂ (Int.castRingHom ℂ) ((zeta M) ^ k) *
          starRingEnd ℂ (V.eval₂ (Int.castRingHom ℂ) ((zeta M) ^ k)) := by
    intro k
    rw [Complex.mul_conj]
  simp_rw [hnorm]
  have heval : ∀ z : ℂ, V.eval₂ (Int.castRingHom ℂ) z =
      ∑ j ∈ Finset.range (V.natDegree + 1), (V.coeff j : ℂ) * z ^ j := by
    intro z
    rw [Polynomial.eval₂_eq_sum_range]
    rfl
  simp_rw [heval, map_sum, map_mul, map_intCast]
  have hexp : ∀ k : ℕ,
      (∑ j ∈ Finset.range (V.natDegree + 1), (V.coeff j : ℂ) * ((zeta M) ^ k) ^ j) *
      (∑ l ∈ Finset.range (V.natDegree + 1), (V.coeff l : ℂ) * starRingEnd ℂ (((zeta M) ^ k) ^ l)) =
      ∑ j ∈ Finset.range (V.natDegree + 1), ∑ l ∈ Finset.range (V.natDegree + 1),
        ((V.coeff j : ℂ) * (V.coeff l : ℂ)) *
          (((zeta M) ^ k) ^ j * starRingEnd ℂ (((zeta M) ^ k) ^ l)) := by
    intro k
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap :
      (∑ j ∈ Finset.range (V.natDegree + 1), ∑ k ∈ Finset.range M,
        ∑ l ∈ Finset.range (V.natDegree + 1),
          ((V.coeff j : ℂ) * (V.coeff l : ℂ)) *
            (((zeta M) ^ k) ^ j * starRingEnd ℂ (((zeta M) ^ k) ^ l))) =
      ∑ j ∈ Finset.range (V.natDegree + 1), ∑ l ∈ Finset.range (V.natDegree + 1),
        ((V.coeff j : ℂ) * (V.coeff l : ℂ)) *
          (∑ k ∈ Finset.range M, (((zeta M) ^ k) ^ j * starRingEnd ℂ (((zeta M) ^ k) ^ l))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjM : j < M := lt_of_lt_of_le (Finset.mem_range.mp hj) hM
  have hinner :
      (∑ l ∈ Finset.range (V.natDegree + 1),
        ((V.coeff j : ℂ) * (V.coeff l : ℂ)) *
          (∑ k ∈ Finset.range M, (((zeta M) ^ k) ^ j * starRingEnd ℂ (((zeta M) ^ k) ^ l)))) =
      ∑ l ∈ Finset.range (V.natDegree + 1),
        if j = l then ((V.coeff j : ℂ) * (V.coeff l : ℂ)) * (M : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlM : l < M := lt_of_lt_of_le (Finset.mem_range.mp hl) hM
    rw [sum_zeta_orthogonality hjM hlM]
    split_ifs <;> ring
  rw [hinner, Finset.sum_ite_eq]
  simp only [hj, ↓reduceIte]
  ring

lemma sum_sq_coeffs_ge_two {V : ℤ[X]} (hV0 : V.coeff 0 = 1) (hdeg : 1 ≤ V.natDegree) :
    (2 : ℝ) ≤ ∑ j ∈ Finset.range (V.natDegree + 1), ((V.coeff j : ℝ) ^ 2) := by
  have h0_mem : 0 ∈ Finset.range (V.natDegree + 1) := Finset.mem_range.mpr (by omega)
  have hd_mem : V.natDegree ∈ Finset.range (V.natDegree + 1) := Finset.mem_range.mpr (by omega)
  have hne : (0 : ℕ) ≠ V.natDegree := by omega
  have hsub : ({0, V.natDegree} : Finset ℕ) ⊆ Finset.range (V.natDegree + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => sq_nonneg (V.coeff i : ℝ))
  rw [Finset.sum_pair hne] at hle
  have hV_ne : V ≠ 0 := ne_zero_of_coeff_zero_eq_one hV0
  have hlead : V.coeff V.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hV_ne
  have hlead_sq : (1 : ℝ) ≤ (V.coeff V.natDegree : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ (V.coeff V.natDegree) ^ 2 := by
      have : 1 ≤ |V.coeff V.natDegree| := Int.one_le_abs hlead
      nlinarith [sq_abs (V.coeff V.natDegree)]
    exact_mod_cast h1
  have h0_sq : (V.coeff 0 : ℝ) ^ 2 = 1 := by simp [hV0]
  linarith

lemma norm_eval_unit_circle_le (V : ℤ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖V.eval₂ (Int.castRingHom ℂ) z‖ ≤
      ∑ j ∈ Finset.range (V.natDegree + 1), |(V.coeff j : ℝ)| := by
  rw [Polynomial.eval₂_eq_sum_range]
  calc ‖∑ j ∈ Finset.range (V.natDegree + 1), (Int.castRingHom ℂ) (V.coeff j) * z ^ j‖
      ≤ ∑ j ∈ Finset.range (V.natDegree + 1), ‖(Int.castRingHom ℂ) (V.coeff j) * z ^ j‖ :=
        norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (V.natDegree + 1), |(V.coeff j : ℝ)| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [hz]

/-- Existence of a unit-circle point $z_V$ avoiding all roots of $Q_0$ with $|V(z_V)| \ge \sqrt{3/2}$. -/
theorem exists_unit_circle_point_large {Q0 V : ℤ[X]}
    (hQ0 : Q0.coeff 0 = 1) (hV0 : V.coeff 0 = 1) (hdeg : 1 ≤ V.natDegree) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ Q0.eval₂ (Int.castRingHom ℂ) z ≠ 0 ∧
      Real.sqrt (3 / 2) ≤ ‖V.eval₂ (Int.castRingHom ℂ) z‖ := by
  set B : ℝ := ∑ j ∈ Finset.range (V.natDegree + 1), |(V.coeff j : ℝ)|
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun j _ => abs_nonneg _
  set M : ℕ := max (V.natDegree + 1) (2 * Q0.natDegree * (Nat.ceil (B ^ 2) + 1) + 1)
  have hM_gt_V : V.natDegree < M := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_ge_Q : 2 * Q0.natDegree * (Nat.ceil (B ^ 2) + 1) + 1 ≤ M := le_max_right _ _
  set f := Int.castRingHom ℂ
  set Z := (Finset.range M).filter (fun k => Q0.eval₂ f ((zeta M) ^ k) = 0)
  set G := (Finset.range M).filter (fun k => Q0.eval₂ f ((zeta M) ^ k) ≠ 0)
  -- Bound |Z| ≤ Q0.natDegree via polynomial roots in ℂ
  have hQ0_map_ne : Q0.map f ≠ 0 := by
    apply ne_zero_of_coeff_zero_eq_one
    simp [f, hQ0]
  have hZ_card : Z.card ≤ Q0.natDegree := by
    have hinj : Set.InjOn (fun k : ℕ => (zeta M) ^ k) (Z : Set ℕ) := by
      intro a ha b hb heq
      have haM : a < M := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hbM : b < M := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      exact zeta_pow_inj haM hbM heq
    have hsub : Z.image (fun k => (zeta M) ^ k) ⊆ (Q0.map f).roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0_map_ne, Polynomial.IsRoot.def,
          Polynomial.eval_map]
      exact (Finset.mem_filter.mp hk).2
    calc Z.card = (Z.image (fun k => (zeta M) ^ k)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Q0.map f).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (Q0.map f).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Q0.map f).natDegree := Polynomial.card_roots' _
      _ ≤ Q0.natDegree := Polynomial.natDegree_map_le
  -- Split Parseval sum over range M into Z and G
  have hsplit :
      (∑ k ∈ Finset.range M, Complex.normSq (V.eval₂ f ((zeta M) ^ k))) =
      (∑ k ∈ Z, Complex.normSq (V.eval₂ f ((zeta M) ^ k))) +
      (∑ k ∈ G, Complex.normSq (V.eval₂ f ((zeta M) ^ k))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun k => Q0.eval₂ f ((zeta M) ^ k) = 0)]
  have htot : (2 : ℝ) * (M : ℝ) ≤ ∑ k ∈ Finset.range M, Complex.normSq (V.eval₂ f ((zeta M) ^ k)) := by
    rw [discrete_parseval_int_poly V hM_gt_V]
    have h2 := sum_sq_coeffs_ge_two hV0 hdeg
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  have hterm_le : ∀ k : ℕ, Complex.normSq (V.eval₂ f ((zeta M) ^ k)) ≤ B ^ 2 := by
    intro k
    have hz1 : ‖(zeta M) ^ k‖ = 1 := by rw [norm_pow, norm_zeta, one_pow]
    have hle := norm_eval_unit_circle_le V hz1
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (V.eval₂ f ((zeta M) ^ k))]
  have hZ_sum : ∑ k ∈ Z, Complex.normSq (V.eval₂ f ((zeta M) ^ k)) ≤ (Q0.natDegree : ℝ) * B ^ 2 := by
    calc ∑ k ∈ Z, Complex.normSq (V.eval₂ f ((zeta M) ^ k))
        ≤ ∑ _k ∈ Z, B ^ 2 := Finset.sum_le_sum fun k _ => hterm_le k
      _ = (Z.card : ℝ) * B ^ 2 := by simp
      _ ≤ (Q0.natDegree : ℝ) * B ^ 2 := by
          have : (Z.card : ℝ) ≤ (Q0.natDegree : ℝ) := by exact_mod_cast hZ_card
          nlinarith [sq_nonneg B]
  have hceil : B ^ 2 ≤ (Nat.ceil (B ^ 2) : ℝ) := Nat.le_ceil _
  have hM_real : (2 : ℝ) * (Q0.natDegree : ℝ) * ((Nat.ceil (B ^ 2) : ℝ) + 1) + 1 ≤ (M : ℝ) := by
    exact_mod_cast hM_ge_Q
  have hG_card_le : (G.card : ℝ) ≤ (M : ℝ) := by
    have : G.card ≤ M := by
      calc G.card ≤ (Finset.range M).card := Finset.card_filter_le _ _
        _ = M := Finset.card_range M
    exact_mod_cast this
  have hG_sum : (3 / 2 : ℝ) * (G.card : ℝ) < ∑ k ∈ G, Complex.normSq (V.eval₂ f ((zeta M) ^ k)) := by
    have hQ_nonneg : (0 : ℝ) ≤ (Q0.natDegree : ℝ) := Nat.cast_nonneg _
    have hQB : (Q0.natDegree : ℝ) * B ^ 2 < (1 / 2 : ℝ) * (M : ℝ) := by nlinarith
    linarith
  -- By pigeonhole, some k ∈ G has normSq ≥ 3 / 2
  have hex : ∃ k ∈ G, (3 / 2 : ℝ) ≤ Complex.normSq (V.eval₂ f ((zeta M) ^ k)) := by
    by_contra hall
    push Not at hall
    have hle : ∑ k ∈ G, Complex.normSq (V.eval₂ f ((zeta M) ^ k)) ≤ (3 / 2 : ℝ) * (G.card : ℝ) := by
      calc ∑ k ∈ G, Complex.normSq (V.eval₂ f ((zeta M) ^ k))
          ≤ ∑ _k ∈ G, (3 / 2 : ℝ) := Finset.sum_le_sum fun k hk => le_of_lt (hall k hk)
        _ = (G.card : ℝ) * (3 / 2 : ℝ) := by simp
        _ = (3 / 2 : ℝ) * (G.card : ℝ) := by ring
    linarith
  rcases hex with ⟨k, hkG, hnsq⟩
  refine ⟨(zeta M) ^ k, ?_, (Finset.mem_filter.mp hkG).2, ?_⟩
  · rw [norm_pow, norm_zeta, one_pow]
  · rw [Complex.normSq_eq_norm_sq] at hnsq
    have := Real.sqrt_le_sqrt hnsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at this

/-! ### 3. Elementary Exponential vs Linear Bound and Coefficient Bound -/

lemma three_halves_pow_ge_quad (m : ℕ) :
    (1 : ℝ) + (m : ℝ) / 2 + (m : ℝ) * ((m : ℝ) - 1) / 8 ≤ ((3 / 2 : ℝ) ^ m) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      cases k with
      | zero => norm_num
      | succ j =>
        have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        push_cast
        nlinarith
    nlinarith

lemma exists_N_exp_beats_linear {c : ℝ} (hc : 0 < c) (a b : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (a : ℝ) + (n : ℝ) * (b : ℝ) + 1 < c * (Real.sqrt (3 / 2)) ^ n := by
  -- Set m = n / 2; then (√(3/2))^n ≥ (3/2)^m ≥ m(m-1)/8, which beats any linear function of n.
  set K : ℕ := Nat.ceil ((8 * (a + 3 * b + 3) : ℝ) / c) + 10
  refine ⟨2 * K, fun n hn => ?_⟩
  set m : ℕ := n / 2
  have hm_ge : K ≤ m := by omega
  have h2m_le : 2 * m ≤ n := Nat.mul_div_le n 2
  have hn_le : n ≤ 2 * m + 1 := by omega
  have hsq : (Real.sqrt (3 / 2)) ^ 2 = (3 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hge1 : (1 : ℝ) ≤ Real.sqrt (3 / 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpow_ge : ((3 / 2 : ℝ) ^ m) ≤ (Real.sqrt (3 / 2)) ^ n := by
    calc (3 / 2 : ℝ) ^ m = ((Real.sqrt (3 / 2)) ^ 2) ^ m := by rw [hsq]
      _ = (Real.sqrt (3 / 2)) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ (Real.sqrt (3 / 2)) ^ n := pow_le_pow_right₀ hge1 h2m_le
  have hquad := three_halves_pow_ge_quad m
  have hK_real : (8 * (a + 3 * b + 3) : ℝ) / c + 10 ≤ (K : ℝ) := by
    have := Nat.le_ceil ((8 * (a + 3 * b + 3) : ℝ) / c)
    push_cast [K]
    linarith
  have hm_real : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hn_real : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hn_le
  have hm_ge10 : (10 : ℝ) ≤ (m : ℝ) := by
    have : (10 : ℝ) ≤ (K : ℝ) := by
      push_cast [K]
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil ((8 * (a + 3 * b + 3) : ℝ) / c))]
    linarith
  have hcm : (8 * (a + 3 * b + 3) : ℝ) < c * (m : ℝ) := by
    have h1 : (8 * (a + 3 * b + 3) : ℝ) / c < (m : ℝ) := by linarith
    have h2 := (div_lt_iff₀ hc).mp h1
    linarith
  have hquad_pos : (a : ℝ) + (2 * (m : ℝ) + 1) * (b : ℝ) + 1 < c * ((m : ℝ) * ((m : ℝ) - 1) / 8) := by
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hstep1 : (8 * (a + 3 * b + 3) : ℝ) * ((m : ℝ) - 1) < (c * (m : ℝ)) * ((m : ℝ) - 1) :=
      mul_lt_mul_of_pos_right hcm (by linarith)
    nlinarith
  have hlin_le : (a : ℝ) + (n : ℝ) * (b : ℝ) + 1 ≤ (a : ℝ) + (2 * (m : ℝ) + 1) * (b : ℝ) + 1 := by
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    nlinarith
  have hrhs_le : c * ((m : ℝ) * ((m : ℝ) - 1) / 8) ≤ c * (Real.sqrt (3 / 2)) ^ n := by
    have h1 : (m : ℝ) * ((m : ℝ) - 1) / 8 ≤ (3 / 2 : ℝ) ^ m := by linarith
    nlinarith
  linarith

/-- If $R = 1 - (1 - X) S$ where every coefficient of $S$ lies in $\{0, 1\}$, then every
coefficient of $R$ has absolute value $\le 1$. -/
lemma abs_coeff_le_one_of_one_sub_one_sub_X_mul {S : ℤ[X]}
    (hS : ∀ j, S.coeff j = 0 ∨ S.coeff j = 1) (j : ℕ) :
    |((1 - (1 - X) * S : ℤ[X]).coeff j : ℝ)| ≤ 1 := by
  have hcoeff : ∀ k : ℕ, (1 - (1 - X) * S : ℤ[X]).coeff k =
      (if k = 0 then 1 - S.coeff 0 else S.coeff (k - 1) - S.coeff k) := by
    intro k
    have hrew : (1 - (1 - X) * S : ℤ[X]) = 1 - S + X * S := by ring
    rw [hrew]
    cases k with
    | zero => simp
    | succ m =>
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
          if_neg (Nat.succ_ne_zero m), Polynomial.coeff_X_mul]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      ring
  rw [hcoeff j]
  split_ifs with h0
  · rcases hS 0 with h | h <;> simp [h]
  · rcases hS (j - 1) with h1 | h1 <;> rcases hS j with h2 | h2 <;> norm_num [h1, h2]

/-- Triangle inequality on the unit circle for $R = 1 - (1 - X) S$ with $0/1$ polynomial $S$. -/
lemma norm_eval_le_natDegree_add_one {S : ℤ[X]}
    (hS : ∀ j, S.coeff j = 0 ∨ S.coeff j = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(1 - (1 - X) * S : ℤ[X]).eval₂ (Int.castRingHom ℂ) z‖ ≤
      ((1 - (1 - X) * S : ℤ[X]).natDegree : ℝ) + 1 := by
  set R : ℤ[X] := 1 - (1 - X) * S
  calc ‖R.eval₂ (Int.castRingHom ℂ) z‖
      ≤ ∑ j ∈ Finset.range (R.natDegree + 1), |(R.coeff j : ℝ)| :=
        norm_eval_unit_circle_le R hz
    _ ≤ ∑ _j ∈ Finset.range (R.natDegree + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => abs_coeff_le_one_of_one_sub_one_sub_X_mul hS j
    _ = (R.natDegree : ℝ) + 1 := by simp

/-! ### 4. Main Algebraic Rigidity Theorems (Step A of Theorem 1) -/

/-- For a fixed pair $(Q_0, R_0)$ with $Q_0(0) = R_0(0) = 1$, there exists a threshold $N$
such that whenever $n \ge N$ and $Q_0^{n-1} \cdot R_n = R_0^n$ for some $R_n = 1 - (1 - X) S_n$
with $0/1$ polynomial $S_n$, we MUST have $R_0 = Q_0$. -/
theorem exists_rigidity_threshold {Q0 R0 : ℤ[X]}
    (hQ0 : Q0.coeff 0 = 1) (hR0 : R0.coeff 0 = 1) :
    ∃ N : ℕ, ∀ (n : ℕ) (Sn : ℤ[X]), N ≤ n →
      (∀ j, Sn.coeff j = 0 ∨ Sn.coeff j = 1) →
      Q0 ^ (n - 1) * (1 - (1 - X) * Sn) = R0 ^ n →
      R0 = Q0 := by
  by_cases hEq : R0 = Q0
  · exact ⟨0, fun _ _ _ _ _ => hEq⟩
  · by_cases hdvd : Q0 ∣ R0
    · rcases hdvd with ⟨V, hV⟩
      have hV0 : V.coeff 0 = 1 := by
        have := congrArg (fun p : ℤ[X] => p.coeff 0) hV
        simp only [Polynomial.mul_coeff_zero, hQ0, hR0, one_mul] at this
        exact this.symm
      have hV_deg : 1 ≤ V.natDegree := by
        by_contra h
        have h0 : V.natDegree = 0 := by omega
        have hV1 : V = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hV0, map_one]
        apply hEq
        rw [hV, hV1, mul_one]
      rcases exists_unit_circle_point_large hQ0 hV0 hV_deg with ⟨zV, hz1, hQz_ne, hVz_ge⟩
      have hQ_pos : 0 < ‖Q0.eval₂ (Int.castRingHom ℂ) zV‖ := norm_pos_iff.mpr hQz_ne
      rcases exists_N_exp_beats_linear hQ_pos Q0.natDegree V.natDegree with ⟨NV, hNV⟩
      refine ⟨max (Q0.natDegree + 1) NV, fun n Sn hn hSn heq => ?_⟩
      exfalso
      set Rn : ℤ[X] := 1 - (1 - X) * Sn
      have hQ0_ne : Q0 ≠ 0 := ne_zero_of_coeff_zero_eq_one hQ0
      have hV_ne : V ≠ 0 := ne_zero_of_coeff_zero_eq_one hV0
      have hRn_eq : Rn = Q0 * V ^ n := by
        have h1 : Q0 ^ (n - 1) * Rn = Q0 ^ (n - 1) * (Q0 * V ^ n) := by
          have hn1 : 1 ≤ n := by omega
          calc Q0 ^ (n - 1) * Rn = R0 ^ n := heq
            _ = (Q0 * V) ^ n := by rw [hV]
            _ = Q0 ^ n * V ^ n := mul_pow Q0 V n
            _ = (Q0 ^ (n - 1) * Q0) * V ^ n := by
                rw [← pow_succ, Nat.sub_add_cancel hn1]
            _ = Q0 ^ (n - 1) * (Q0 * V ^ n) := by ring
        exact mul_left_cancel₀ (pow_ne_zero (n - 1) hQ0_ne) h1
      have hdeg_Rn : Rn.natDegree = Q0.natDegree + n * V.natDegree := by
        rw [hRn_eq, Polynomial.natDegree_mul hQ0_ne (pow_ne_zero n hV_ne),
            Polynomial.natDegree_pow]
      have hupper : ‖Rn.eval₂ (Int.castRingHom ℂ) zV‖ ≤
          (Q0.natDegree : ℝ) + (n : ℝ) * (V.natDegree : ℝ) + 1 := by
        have h1 := norm_eval_le_natDegree_add_one hSn hz1
        simpa [Rn, hdeg_Rn, Nat.cast_add, Nat.cast_mul] using h1
      have hlower : ‖Q0.eval₂ (Int.castRingHom ℂ) zV‖ * (Real.sqrt (3 / 2)) ^ n ≤
          ‖Rn.eval₂ (Int.castRingHom ℂ) zV‖ := by
        rw [hRn_eq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hVz_ge n)
          (norm_nonneg _)
      have hstrict := hNV n (le_trans (le_max_right _ _) hn)
      linarith
    · -- Q0 does not divide R0: already impossible as soon as n > Q0.natDegree!
      refine ⟨Q0.natDegree + 1, fun n Sn hn _ heq => ?_⟩
      exfalso
      exact hdvd (int_dvd_of_pow_dvd_pow_succ hQ0 hR0 (by omega) ⟨1 - (1 - X) * Sn, heq.symm⟩)

/-- **Uniform Horizon Rigidity Theorem (Section 4 + Step A of Theorem 1):**
Given any $Q_0 \in \mathbb{Z}[X]$ with $Q_0(0) = 1$ and any crossing degree bound $K_3 \in \mathbb{N}$,
there exists a FIXED horizon $k_0 = k_0(Q_0, K_3)$ (independent of the scale $M_0$) such that
for EVERY $S_0$ supported on $\{1, \dots, K_3\}$ with $0/1$ coefficients, writing
$R_0 = 1 - (1 - X) S_0$, if there exist $n \ge k_0$ and a $0/1$ polynomial $S_n$ such that
$Q_0^{n-1} (1 - (1 - X) S_n) = R_0^n$, then $R_0 = Q_0$. -/
theorem exists_uniform_horizon_rigidity {Q0 : ℤ[X]} (hQ0 : Q0.coeff 0 = 1) (K3 : ℕ) :
    ∃ k0 : ℕ, ∀ (S0 : ℤ[X]),
      S0.coeff 0 = 0 →
      (∀ j, S0.coeff j = 0 ∨ S0.coeff j = 1) →
      (∀ j > K3, S0.coeff j = 0) →
      ∀ (n : ℕ) (Sn : ℤ[X]), k0 ≤ n →
        (∀ j, Sn.coeff j = 0 ∨ Sn.coeff j = 1) →
        Q0 ^ (n - 1) * (1 - (1 - X) * Sn) = (1 - (1 - X) * S0) ^ n →
        (1 - (1 - X) * S0 : ℤ[X]) = Q0 := by
  classical
  -- Parametrize all 2^K3 candidate polynomials S0 by subsets T ⊆ {1, ..., K3}
  let polyOf (T : Finset ℕ) : ℤ[X] := ∑ j ∈ T, X ^ j
  let cand : Finset (Finset ℕ) := (Finset.Icc 1 K3).powerset
  have hR0_coeff0 : ∀ T ∈ cand, (1 - (1 - X) * polyOf T : ℤ[X]).coeff 0 = 1 := by
    intro T hT
    have h0not : 0 ∉ T := by
      intro h0
      have := Finset.mem_Icc.mp (Finset.mem_powerset.mp hT h0)
      omega
    have hS0 : (polyOf T).coeff 0 = 0 := by
      change (Polynomial.lcoeff ℤ 0) (∑ j ∈ T, X ^ j) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj0 : j ≠ 0 := fun h => h0not (h ▸ hj)
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, hj0.symm]
    have hrew : (1 - (1 - X) * polyOf T : ℤ[X]) = 1 - polyOf T + X * polyOf T := by ring
    rw [hrew]
    simp [hS0]
  have hN : ∀ T ∈ cand, ∃ N : ℕ, ∀ (n : ℕ) (Sn : ℤ[X]), N ≤ n →
      (∀ j, Sn.coeff j = 0 ∨ Sn.coeff j = 1) →
      Q0 ^ (n - 1) * (1 - (1 - X) * Sn) = (1 - (1 - X) * polyOf T) ^ n →
      (1 - (1 - X) * polyOf T : ℤ[X]) = Q0 :=
    fun T hT => exists_rigidity_threshold hQ0 (hR0_coeff0 T hT)
  choose N_of hN_of using hN
  refine ⟨cand.sup (fun T => if hT : T ∈ cand then N_of T hT else 0), ?_⟩
  intro S0 hS0_zero hS0_bin hS0_deg n Sn hn hSn heq
  let T : Finset ℕ := (Finset.Icc 1 K3).filter (fun j => S0.coeff j = 1)
  have hT_mem : T ∈ cand := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hS0_eq : S0 = polyOf T := by
    ext j
    have hpoly_coeff : (polyOf T).coeff j = ∑ i ∈ T, if j = i then (1 : ℤ) else 0 := by
      change (Polynomial.lcoeff ℤ j) (∑ i ∈ T, X ^ i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    rw [hpoly_coeff]
    by_cases hj : j ∈ T
    · rw [Finset.sum_ite_eq T j (fun _ => (1 : ℤ)), if_pos hj]
      exact (Finset.mem_filter.mp hj).2
    · rw [Finset.sum_ite_eq T j (fun _ => (1 : ℤ)), if_neg hj]
      by_cases hj0 : j = 0
      · subst hj0; exact hS0_zero
      · by_cases hjK : j ≤ K3
        · rcases hS0_bin j with h0 | h1
          · exact h0
          · exfalso
            apply hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjK⟩, h1⟩
        · exact hS0_deg j (by omega)
  have hN_le : N_of T hT_mem ≤ cand.sup (fun U => if hU : U ∈ cand then N_of U hU else 0) := by
    have := Finset.le_sup (f := fun U => if hU : U ∈ cand then N_of U hU else 0) hT_mem
    simpa [hT_mem] using this
  rw [hS0_eq] at heq ⊢
  exact hN_of T hT_mem n Sn (le_trans hN_le hn) hSn heq

/-! ### 5. Immediate Consequences of $R_0 = Q_0$ (Corollary 1 & Modular Direct Sum) -/

/-- From $1 - (1 - X) S_0 = 1 + (1 - X) P_1$, we deduce $P_1 = -S_0$, hence global uniqueness
$1 + p_1(n) \in \{0, 1\}$ for ALL $n \in \mathbb{N}$. -/
theorem global_uniqueness_from_rigidity {P1 S0 : ℤ[X]}
    (hS0 : ∀ j, S0.coeff j = 0 ∨ S0.coeff j = 1)
    (heq : (1 - (1 - X) * S0 : ℤ[X]) = 1 + (1 - X) * P1) :
    P1 = -S0 ∧ ∀ j, (1 + P1.coeff j = 0 ∨ 1 + P1.coeff j = 1) := by
  have h1X_ne : (1 - X : ℤ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : ℤ[X] => p.coeff 0) h
    simp at this
  have hmul : (1 - X : ℤ[X]) * P1 = (1 - X : ℤ[X]) * (-S0) := by
    linear_combination -heq
  have hP1 : P1 = -S0 := mul_left_cancel₀ h1X_ne hmul
  refine ⟨hP1, fun j => ?_⟩
  rw [hP1, Polynomial.coeff_neg]
  rcases hS0 j with h0 | h1
  · right; omega
  · left; omega

/-- From $(1 - X) A_0 B_0 = Q_0 (1 - X^{M_0})$ with $Q_0 = 1 - (1 - X) S_0$, we obtain
$A_0(1) B_0(1) = M_0$ and $A_0(X) B_0(X) \equiv \sum_{r < M_0} X^r \pmod{X^{M_0} - 1}$. -/
theorem modular_factorization_from_rigidity {A0 B0 S0 : ℤ[X]} {M0 : ℕ}
    (hM0 : 0 < M0)
    (hid : (1 - X : ℤ[X]) * (A0 * B0) = (1 - (1 - X) * S0) * (1 - X ^ M0)) :
    (A0 * B0 = (∑ r ∈ Finset.range M0, X ^ r) + (X ^ M0 - 1) * S0) ∧
    (A0.eval 1 * B0.eval 1 = (M0 : ℤ)) := by
  have hgeom : (1 - X : ℤ[X]) * (∑ r ∈ Finset.range M0, X ^ r) = 1 - X ^ M0 := by
    have := geom_sum_mul_neg (X : ℤ[X]) M0
    simpa [mul_comm] using this
  have h1X_ne : (1 - X : ℤ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : ℤ[X] => p.coeff 0) h
    simp at this
  have hmul : (1 - X : ℤ[X]) * (A0 * B0) =
      (1 - X : ℤ[X]) * ((∑ r ∈ Finset.range M0, X ^ r) + (X ^ M0 - 1) * S0) := by
    calc (1 - X) * (A0 * B0)
        = (1 - (1 - X) * S0) * (1 - X ^ M0) := hid
      _ = (1 - X ^ M0) + (1 - X) * ((X ^ M0 - 1) * S0) := by ring
      _ = (1 - X) * (∑ r ∈ Finset.range M0, X ^ r) + (1 - X) * ((X ^ M0 - 1) * S0) := by rw [hgeom]
      _ = (1 - X) * ((∑ r ∈ Finset.range M0, X ^ r) + (X ^ M0 - 1) * S0) := by ring
  have hAB : A0 * B0 = (∑ r ∈ Finset.range M0, X ^ r) + (X ^ M0 - 1) * S0 :=
    mul_left_cancel₀ h1X_ne hmul
  refine ⟨hAB, ?_⟩
  have hev := congrArg (Polynomial.evalRingHom (1 : ℤ)) hAB
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_sum,
             Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow, sub_self,
             zero_mul, add_zero, Finset.sum_const, Finset.card_range,
             nsmul_eq_mul, mul_one] at hev
  exact hev

end AlmostPerfect
