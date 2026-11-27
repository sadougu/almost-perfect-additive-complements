import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Self-Contained Spectral Gap and Chen's Conjecture for Perfect Additive Complements

This file formally verifies Proposition B (and the exact mixed-radix structure of
Proposition A) from:
  "Complete Structure of Almost Perfect Additive Complements
   and Resolution of the van Doorn–Liu–Tang Conjecture".

For any radix sequence $m : \mathbb{N} \to \mathbb{N}$ with $m_k \ge 2$ for all $k$,
we construct the mixed-radix perfect additive complements $A', B' \subseteq \mathbb{N}$,
prove $A' \oplus B' = \mathbb{N}$ on every modulus block $[0, M_k)$, and formally prove:
1. $\limsup_{x \to \infty} \frac{A'(x) B'(x)}{x} \le 2$ (upper bound),
2. $\limsup_{x \to \infty} \frac{A'(x) B'(x)}{x} \ge \frac{3}{2}$ (Chen's conjecture),
3. $\limsup_{x \to \infty} \frac{A'(x) B'(x)}{x} < \frac{8}{5} \implies
    \limsup_{x \to \infty} \frac{A'(x) B'(x)}{x} = \frac{3}{2}$
   (van Doorn–Liu–Tang spectral gap exclusion of $(\frac{3}{2}, \frac{8}{5})$).
-/

open Finset Filter BigOperators

namespace AlmostPerfect

section MixedRadix

variable (m : ℕ → ℕ)

/-- Moduli $M_0 = 1$, $M_{k+1} = m_k M_k$ (0-indexed radices $m_k \ge 2$). -/
def M : ℕ → ℕ
  | 0 => 1
  | k + 1 => m k * M k

/-- Block cardinality $A_k = |A' \cap [0, M_k - 1]|$. -/
def blockA : ℕ → ℕ
  | 0 => 1
  | k + 1 => if Even k then m k * blockA k else blockA k

/-- Block cardinality $B_k = |B' \cap [0, M_k - 1]|$. -/
def blockB : ℕ → ℕ
  | 0 => 1
  | k + 1 => if Even k then blockB k else m k * blockB k

/-- Block maximum $a_k = \max(A' \cap [0, M_k - 1])$. -/
def maxA : ℕ → ℕ
  | 0 => 0
  | k + 1 => if Even k then (m k - 1) * M m k + maxA k else maxA k

/-- Block maximum $b_k = \max(B' \cap [0, M_k - 1])$. -/
def maxB : ℕ → ℕ
  | 0 => 0
  | k + 1 => if Even k then maxB k else (m k - 1) * M m k + maxB k

/-- Explicit finite block $A' \cap [0, M_k - 1]$. -/
def setA : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 =>
    if Even k then
      (Finset.range (m k)).biUnion (fun d => (setA k).image (fun a => d * M m k + a))
    else setA k

/-- Explicit finite block $B' \cap [0, M_k - 1]$. -/
def setB : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 =>
    if Even k then setB k
    else
      (Finset.range (m k)).biUnion (fun d => (setB k).image (fun b => d * M m k + b))

variable {m}

lemma M_pos (hm : ∀ k, 2 ≤ m k) : ∀ k, 0 < M m k
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.mul_pos (by have := hm k; omega) (M_pos hm k)

lemma two_pow_le_M (hm : ∀ k, 2 ≤ m k) : ∀ k, 2 ^ k ≤ M m k
  | 0 => le_refl 1
  | k + 1 => by
    rw [pow_succ', M]
    exact Nat.mul_le_mul (hm k) (two_pow_le_M hm k)

lemma lt_M_succ (hm : ∀ k, 2 ≤ m k) (n : ℕ) : n < M m (n + 1) := by
  have h0 : n < 2 ^ n := Nat.lt_two_pow_self
  have h1 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
  exact lt_of_lt_of_le (lt_of_lt_of_le h0 h1) (two_pow_le_M hm (n + 1))

lemma M_mono (hm : ∀ k, 2 ≤ m k) {i j : ℕ} (hij : i ≤ j) : M m i ≤ M m j := by
  induction hij with
  | refl => exact le_refl _
  | step _ ih =>
    rename_i k _
    calc M m i ≤ M m k := ih
      _ = 1 * M m k := (one_mul _).symm
      _ ≤ m k * M m k := Nat.mul_le_mul_right _ (by have := hm k; omega)

lemma blockA_mul_blockB : ∀ k, blockA m k * blockB m k = M m k
  | 0 => rfl
  | k + 1 => by
    simp only [blockA, blockB, M]
    split_ifs <;> rw [← blockA_mul_blockB k] <;> ring

lemma blockA_pos (hm : ∀ k, 2 ≤ m k) (k : ℕ) : 0 < blockA m k := by
  have h := M_pos hm k
  rw [← blockA_mul_blockB k] at h
  exact Nat.pos_of_mul_pos_right h

lemma blockB_pos (hm : ∀ k, 2 ≤ m k) (k : ℕ) : 0 < blockB m k := by
  have h := M_pos hm k
  rw [← blockA_mul_blockB k] at h
  exact Nat.pos_of_mul_pos_left h

lemma maxA_add_maxB (hm : ∀ k, 2 ≤ m k) : ∀ k, maxA m k + maxB m k = M m k - 1
  | 0 => rfl
  | k + 1 => by
    have hM := M_pos hm k
    have hmk := hm k
    have ih := maxA_add_maxB hm k
    simp only [maxA, maxB, M]
    split_ifs
    · have h1 : (m k - 1) * M m k + M m k = m k * M m k := by
        calc (m k - 1) * M m k + M m k = (m k - 1 + 1) * M m k := by ring
          _ = m k * M m k := by rw [Nat.sub_add_cancel (by omega)]
      omega
    · have h1 : (m k - 1) * M m k + M m k = m k * M m k := by
        calc (m k - 1) * M m k + M m k = (m k - 1 + 1) * M m k := by ring
          _ = m k * M m k := by rw [Nat.sub_add_cancel (by omega)]
      omega

lemma setA_le_maxA (hm : ∀ k, 2 ≤ m k) : ∀ k, ∀ a ∈ setA m k, a ≤ maxA m k
  | 0, a, ha => by simp [setA, maxA] at ha ⊢; exact ha
  | k + 1, a, ha => by
    simp only [setA, maxA] at ha ⊢
    split_ifs at ha ⊢ with he
    · rcases Finset.mem_biUnion.mp ha with ⟨d, hd, hda⟩
      rcases Finset.mem_image.mp hda with ⟨a0, ha0, rfl⟩
      have hd_le : d ≤ m k - 1 := by
        have := Finset.mem_range.mp hd
        omega
      have ha0_le := setA_le_maxA hm k a0 ha0
      have hmul : d * M m k ≤ (m k - 1) * M m k := Nat.mul_le_mul_right _ hd_le
      omega
    · exact setA_le_maxA hm k a ha

lemma setB_le_maxB (hm : ∀ k, 2 ≤ m k) : ∀ k, ∀ b ∈ setB m k, b ≤ maxB m k
  | 0, b, hb => by simp [setB, maxB] at hb ⊢; exact hb
  | k + 1, b, hb => by
    simp only [setB, maxB] at hb ⊢
    split_ifs at hb ⊢ with he
    · exact setB_le_maxB hm k b hb
    · rcases Finset.mem_biUnion.mp hb with ⟨d, hd, hdb⟩
      rcases Finset.mem_image.mp hdb with ⟨b0, hb0, rfl⟩
      have hd_le : d ≤ m k - 1 := by
        have := Finset.mem_range.mp hd
        omega
      have hb0_le := setB_le_maxB hm k b0 hb0
      have hmul : d * M m k ≤ (m k - 1) * M m k := Nat.mul_le_mul_right _ hd_le
      omega

lemma setA_lt_M (hm : ∀ k, 2 ≤ m k) (k : ℕ) {a : ℕ} (ha : a ∈ setA m k) : a < M m k := by
  have h1 := setA_le_maxA hm k a ha
  have h2 := maxA_add_maxB hm k
  have h3 := M_pos hm k
  omega

lemma setB_lt_M (hm : ∀ k, 2 ≤ m k) (k : ℕ) {b : ℕ} (hb : b ∈ setB m k) : b < M m k := by
  have h1 := setB_le_maxB hm k b hb
  have h2 := maxA_add_maxB hm k
  have h3 := M_pos hm k
  omega

lemma zero_mem_setA (hm : ∀ k, 2 ≤ m k) : ∀ k, 0 ∈ setA m k
  | 0 => Finset.mem_singleton_self 0
  | k + 1 => by
    simp only [setA]
    split_ifs
    · refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by have := hm k; omega), ?_⟩
      refine Finset.mem_image.mpr ⟨0, zero_mem_setA hm k, by simp⟩
    · exact zero_mem_setA hm k

lemma zero_mem_setB (hm : ∀ k, 2 ≤ m k) : ∀ k, 0 ∈ setB m k
  | 0 => Finset.mem_singleton_self 0
  | k + 1 => by
    simp only [setB]
    split_ifs
    · exact zero_mem_setB hm k
    · refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by have := hm k; omega), ?_⟩
      refine Finset.mem_image.mpr ⟨0, zero_mem_setB hm k, by simp⟩

lemma setA_card (hm : ∀ k, 2 ≤ m k) : ∀ k, (setA m k).card = blockA m k
  | 0 => rfl
  | k + 1 => by
    simp only [setA, blockA]
    split_ifs
    · rw [Finset.card_biUnion]
      · simp only [Finset.card_image_of_injective _ (add_right_injective _),
                   setA_card hm k, Finset.sum_const, Finset.card_range, smul_eq_mul]
      · intro d1 _ d2 _ hne
        exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
          rcases Finset.mem_image.mp hx1 with ⟨a1, ha1, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨a2, ha2, heq⟩
          have ha1_lt := setA_lt_M hm k ha1
          have ha2_lt := setA_lt_M hm k ha2
          have hM := M_pos hm k
          have hdiv : (d2 * M m k + a2) / M m k = (d1 * M m k + a1) / M m k := congrArg (· / M m k) heq
          rw [mul_comm d2 (M m k), mul_comm d1 (M m k), Nat.mul_add_div hM, Nat.mul_add_div hM,
              Nat.div_eq_of_lt ha2_lt, Nat.div_eq_of_lt ha1_lt, add_zero, add_zero] at hdiv
          exact hne hdiv.symm
    · exact setA_card hm k

lemma setB_card (hm : ∀ k, 2 ≤ m k) : ∀ k, (setB m k).card = blockB m k
  | 0 => rfl
  | k + 1 => by
    simp only [setB, blockB]
    split_ifs
    · exact setB_card hm k
    · rw [Finset.card_biUnion]
      · simp only [Finset.card_image_of_injective _ (add_right_injective _),
                   setB_card hm k, Finset.sum_const, Finset.card_range, smul_eq_mul]
      · intro d1 _ d2 _ hne
        exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
          rcases Finset.mem_image.mp hx1 with ⟨b1, hb1, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨b2, hb2, heq⟩
          have hb1_lt := setB_lt_M hm k hb1
          have hb2_lt := setB_lt_M hm k hb2
          have hM := M_pos hm k
          have hdiv : (d2 * M m k + b2) / M m k = (d1 * M m k + b1) / M m k := congrArg (· / M m k) heq
          rw [mul_comm d2 (M m k), mul_comm d1 (M m k), Nat.mul_add_div hM, Nat.mul_add_div hM,
              Nat.div_eq_of_lt hb2_lt, Nat.div_eq_of_lt hb1_lt, add_zero, add_zero] at hdiv
          exact hne hdiv.symm

/-- Every mixed-radix block satisfies the exact direct-sum property $A'_k \oplus B'_k = [0, M_k)$. -/
theorem mixed_radix_perfect (hm : ∀ k, 2 ≤ m k) :
    ∀ k n, n < M m k → ∃! p : ℕ × ℕ, p.1 ∈ setA m k ∧ p.2 ∈ setB m k ∧ p.1 + p.2 = n
  | 0, n, hn => by
    have hn0 : n = 0 := by simp [M] at hn; omega
    subst hn0
    refine ⟨(0, 0), ⟨by simp [setA], by simp [setB], rfl⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb, _⟩
    simp [setA, setB] at ha hb
    exact Prod.ext ha hb
  | k + 1, n, hn => by
    have hM := M_pos hm k
    set q := n / M m k
    set r := n % M m k
    have hq_lt : q < m k := by
      have : n < m k * M m k := hn
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr_lt : r < M m k := Nat.mod_lt n hM
    have hqr : q * M m k + r = n := by
      rw [mul_comm]; exact Nat.div_add_mod n (M m k)
    rcases mixed_radix_perfect hm k r hr_lt with ⟨⟨a0, b0⟩, ⟨ha0, hb0, hab0⟩, huniq⟩
    by_cases he : Even k
    · refine ⟨(q * M m k + a0, b0), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · simp only [setA, if_pos he]
          exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq_lt,
            Finset.mem_image.mpr ⟨a0, ha0, rfl⟩⟩
        · simp only [setB, if_pos he]; exact hb0
        · omega
      · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
        simp only [setA, setB, if_pos he] at ha hb
        rcases Finset.mem_biUnion.mp ha with ⟨d, hd, hda⟩
        rcases Finset.mem_image.mp hda with ⟨a1, ha1, rfl⟩
        have hsum_lt : a1 + b < M m k := by
          have := setA_le_maxA hm k a1 ha1
          have := setB_le_maxB hm k b hb
          have := maxA_add_maxB hm k
          omega
        have hdiv : d = q := by
          have : (M m k * d + (a1 + b)) / M m k = n / M m k := by
            congr 1; linarith
          rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hsum_lt, add_zero] at this
          exact this
        have hmod : a1 + b = r := by
          have : (d * M m k + (a1 + b)) % M m k = n % M m k := by
            congr 1; omega
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsum_lt] at this
          exact this
        have hpair : (a1, b) = (a0, b0) := huniq (a1, b) ⟨ha1, hb, hmod⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        rw [hdiv]
    · refine ⟨(a0, q * M m k + b0), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · simp only [setA, if_neg he]; exact ha0
        · simp only [setB, if_neg he]
          exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq_lt,
            Finset.mem_image.mpr ⟨b0, hb0, rfl⟩⟩
        · omega
      · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
        simp only [setA, setB, if_neg he] at ha hb
        rcases Finset.mem_biUnion.mp hb with ⟨d, hd, hdb⟩
        rcases Finset.mem_image.mp hdb with ⟨b1, hb1, rfl⟩
        have hsum_lt : a + b1 < M m k := by
          have := setA_le_maxA hm k a ha
          have := setB_le_maxB hm k b1 hb1
          have := maxA_add_maxB hm k
          omega
        have hdiv : d = q := by
          have : (M m k * d + (a + b1)) / M m k = n / M m k := by
            congr 1; linarith
          rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hsum_lt, add_zero] at this
          exact this
        have hmod : a + b1 = r := by
          have : (d * M m k + (a + b1)) % M m k = n % M m k := by
            congr 1; omega
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsum_lt] at this
          exact this
        have hpair : (a, b1) = (a0, b0) := huniq (a, b1) ⟨ha, hb1, hmod⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        rw [hdiv]

lemma setA_filter_lt (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    (setA m (k + 1)).filter (· < M m k) = setA m k := by
  ext x
  simp only [Finset.mem_filter, setA]
  split_ifs with he
  · constructor
    · rintro ⟨hx, hlt⟩
      rcases Finset.mem_biUnion.mp hx with ⟨d, _, hdx⟩
      rcases Finset.mem_image.mp hdx with ⟨a0, ha0, rfl⟩
      have hd0 : d = 0 := by
        by_contra hd
        have : M m k ≤ d * M m k := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd)
        omega
      simpa [hd0] using ha0
    · intro hx
      refine ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by have := hm k; omega),
        Finset.mem_image.mpr ⟨x, hx, by simp⟩⟩, setA_lt_M hm k hx⟩
  · exact ⟨fun h => h.1, fun hx => ⟨hx, setA_lt_M hm k hx⟩⟩

lemma setB_filter_lt (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    (setB m (k + 1)).filter (· < M m k) = setB m k := by
  ext x
  simp only [Finset.mem_filter, setB]
  split_ifs with he
  · exact ⟨fun h => h.1, fun hx => ⟨hx, setB_lt_M hm k hx⟩⟩
  · constructor
    · rintro ⟨hx, hlt⟩
      rcases Finset.mem_biUnion.mp hx with ⟨d, _, hdx⟩
      rcases Finset.mem_image.mp hdx with ⟨b0, hb0, rfl⟩
      have hd0 : d = 0 := by
        by_contra hd
        have : M m k ≤ d * M m k := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd)
        omega
      simpa [hd0] using hb0
    · intro hx
      refine ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by have := hm k; omega),
        Finset.mem_image.mpr ⟨x, hx, by simp⟩⟩, setB_lt_M hm k hx⟩

lemma setA_filter_le_eq (hm : ∀ k, 2 ≤ m k) {i j n : ℕ} (hij : i ≤ j) (hn : n < M m i) :
    (setA m j).filter (· ≤ n) = (setA m i).filter (· ≤ n) := by
  induction hij with
  | refl => rfl
  | step hle ih =>
    rename_i k
    rw [← ih]
    have hnk : n < M m k := lt_of_lt_of_le hn (M_mono hm hle)
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxn⟩
      have hxlt : x < M m k := lt_of_le_of_lt hxn hnk
      have hx_in : x ∈ (setA m (k + 1)).filter (· < M m k) := Finset.mem_filter.mpr ⟨hx, hxlt⟩
      rw [setA_filter_lt hm k] at hx_in
      exact ⟨hx_in, hxn⟩
    · rintro ⟨hx, hxn⟩
      rw [← setA_filter_lt hm k] at hx
      exact ⟨(Finset.mem_filter.mp hx).1, hxn⟩

lemma setB_filter_le_eq (hm : ∀ k, 2 ≤ m k) {i j n : ℕ} (hij : i ≤ j) (hn : n < M m i) :
    (setB m j).filter (· ≤ n) = (setB m i).filter (· ≤ n) := by
  induction hij with
  | refl => rfl
  | step hle ih =>
    rename_i k
    rw [← ih]
    have hnk : n < M m k := lt_of_lt_of_le hn (M_mono hm hle)
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxn⟩
      have hxlt : x < M m k := lt_of_le_of_lt hxn hnk
      have hx_in : x ∈ (setB m (k + 1)).filter (· < M m k) := Finset.mem_filter.mpr ⟨hx, hxlt⟩
      rw [setB_filter_lt hm k] at hx_in
      exact ⟨hx_in, hxn⟩
    · rintro ⟨hx, hxn⟩
      rw [← setB_filter_lt hm k] at hx
      exact ⟨(Finset.mem_filter.mp hx).1, hxn⟩

/-- Integer counting functions $A'(n) = |A' \cap [0, n]|$ and $B'(n) = |B' \cap [0, n]|$. -/
def countANat (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((setA m (n + 1)).filter (· ≤ n)).card

def countBNat (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((setB m (n + 1)).filter (· ≤ n)).card

lemma countANat_eq_of_lt (hm : ∀ k, 2 ≤ m k) {k n : ℕ} (hn : n < M m k) :
    countANat m n = ((setA m k).filter (· ≤ n)).card := by
  unfold countANat
  rcases le_total k (n + 1) with hle | hle
  · rw [setA_filter_le_eq hm hle hn]
  · rw [← setA_filter_le_eq hm hle (lt_M_succ hm n)]

lemma countBNat_eq_of_lt (hm : ∀ k, 2 ≤ m k) {k n : ℕ} (hn : n < M m k) :
    countBNat m n = ((setB m k).filter (· ≤ n)).card := by
  unfold countBNat
  rcases le_total k (n + 1) with hle | hle
  · rw [setB_filter_le_eq hm hle hn]
  · rw [← setB_filter_le_eq hm hle (lt_M_succ hm n)]

lemma countANat_le_blockA (hm : ∀ k, 2 ≤ m k) {k n : ℕ} (hn : n < M m k) :
    countANat m n ≤ blockA m k := by
  rw [countANat_eq_of_lt hm hn, ← setA_card hm k]
  exact Finset.card_filter_le _ _

lemma countBNat_le_blockB (hm : ∀ k, 2 ≤ m k) {k n : ℕ} (hn : n < M m k) :
    countBNat m n ≤ blockB m k := by
  rw [countBNat_eq_of_lt hm hn, ← setB_card hm k]
  exact Finset.card_filter_le _ _

lemma countANat_maxA (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    countANat m (maxA m k) = blockA m k := by
  have hlt : maxA m k < M m k := by
    have := maxA_add_maxB hm k; have := M_pos hm k; omega
  rw [countANat_eq_of_lt hm hlt, ← setA_card hm k]
  congr 1
  exact Finset.filter_true_of_mem fun a ha => setA_le_maxA hm k a ha

lemma countBNat_maxB (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    countBNat m (maxB m k) = blockB m k := by
  have hlt : maxB m k < M m k := by
    have := maxA_add_maxB hm k; have := M_pos hm k; omega
  rw [countBNat_eq_of_lt hm hlt, ← setB_card hm k]
  congr 1
  exact Finset.filter_true_of_mem fun b hb => setB_le_maxB hm k b hb

lemma countANat_block_even (hm : ∀ k, 2 ≤ m k) {k q r : ℕ}
    (he : Even k) (hq : q < m k) (hr : r < M m k) :
    countANat m (q * M m k + r) = q * blockA m k + countANat m r := by
  have hM := M_pos hm k
  have hlt : q * M m k + r < M m (k + 1) := by
    simp only [M]
    have : (q + 1) * M m k ≤ m k * M m k := Nat.mul_le_mul_right _ hq
    linarith
  rw [countANat_eq_of_lt hm hlt, countANat_eq_of_lt hm hr]
  simp only [setA, if_pos he]
  have hpart :
      ((Finset.range (m k)).biUnion (fun d => (setA m k).image (fun a => d * M m k + a))).filter
        (· ≤ q * M m k + r) =
      ((Finset.range q).biUnion (fun d => (setA m k).image (fun a => d * M m k + a))) ∪
      ((setA m k).filter (· ≤ r)).image (fun a => q * M m k + a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
               Finset.mem_union]
    constructor
    · rintro ⟨⟨d, hd, a, ha, rfl⟩, hle⟩
      have ha_lt := setA_lt_M hm k ha
      by_cases hdq : d < q
      · left; exact ⟨d, hdq, a, ha, rfl⟩
      · have hd_eq : d = q := by
          by_contra hne
          have : q + 1 ≤ d := by omega
          have : (q + 1) * M m k ≤ d * M m k := Nat.mul_le_mul_right _ this
          linarith
        subst hd_eq
        right; exact ⟨a, ⟨ha, by omega⟩, rfl⟩
    · rintro (⟨d, hdq, a, ha, rfl⟩ | ⟨a, ⟨ha, har⟩, rfl⟩)
      · have ha_lt := setA_lt_M hm k ha
        have h1 : (d + 1) * M m k ≤ q * M m k := Nat.mul_le_mul_right _ hdq
        refine ⟨⟨d, lt_trans hdq hq, a, ha, rfl⟩, by linarith⟩
      · exact ⟨⟨q, hq, a, ha, rfl⟩, by omega⟩
  rw [hpart, Finset.card_union_of_disjoint]
  · rw [Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (add_right_injective _),
                 setA_card hm k, Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro d1 _ d2 _ hne
      exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
        rcases Finset.mem_image.mp hx1 with ⟨a1, ha1, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨a2, ha2, heq⟩
        have hdiv := congrArg (· / M m k) heq
        rw [mul_comm d2 (M m k), mul_comm d1 (M m k), Nat.mul_add_div hM, Nat.mul_add_div hM,
            Nat.div_eq_of_lt (setA_lt_M hm k ha2), Nat.div_eq_of_lt (setA_lt_M hm k ha1),
            add_zero, add_zero] at hdiv
        exact hne hdiv.symm
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_biUnion.mp hx1 with ⟨d, hd, hdx⟩
    rcases Finset.mem_image.mp hdx with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨a2, ha2, heq⟩
    have hdq : d < q := Finset.mem_range.mp hd
    have h1 : (d + 1) * M m k ≤ q * M m k := Nat.mul_le_mul_right _ hdq
    have ha1_lt := setA_lt_M hm k ha1
    linarith

lemma countBNat_block_even (hm : ∀ k, 2 ≤ m k) {k n : ℕ}
    (he : Even k) (hge : M m k ≤ n) (hlt : n < M m (k + 1)) :
    countBNat m n = blockB m k := by
  rw [countBNat_eq_of_lt hm hlt]
  simp only [setB, if_pos he]
  rw [← setB_card hm k]
  congr 1
  exact Finset.filter_true_of_mem fun b hb => le_trans (le_of_lt (setB_lt_M hm k hb)) hge

lemma countBNat_block_odd (hm : ∀ k, 2 ≤ m k) {k q r : ℕ}
    (ho : ¬ Even k) (hq : q < m k) (hr : r < M m k) :
    countBNat m (q * M m k + r) = q * blockB m k + countBNat m r := by
  have hM := M_pos hm k
  have hlt : q * M m k + r < M m (k + 1) := by
    simp only [M]
    have : (q + 1) * M m k ≤ m k * M m k := Nat.mul_le_mul_right _ hq
    linarith
  rw [countBNat_eq_of_lt hm hlt, countBNat_eq_of_lt hm hr]
  simp only [setB, if_neg ho]
  have hpart :
      ((Finset.range (m k)).biUnion (fun d => (setB m k).image (fun b => d * M m k + b))).filter
        (· ≤ q * M m k + r) =
      ((Finset.range q).biUnion (fun d => (setB m k).image (fun b => d * M m k + b))) ∪
      ((setB m k).filter (· ≤ r)).image (fun b => q * M m k + b) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
               Finset.mem_union]
    constructor
    · rintro ⟨⟨d, hd, b, hb, rfl⟩, hle⟩
      have hb_lt := setB_lt_M hm k hb
      by_cases hdq : d < q
      · left; exact ⟨d, hdq, b, hb, rfl⟩
      · have hd_eq : d = q := by
          by_contra hne
          have : q + 1 ≤ d := by omega
          have : (q + 1) * M m k ≤ d * M m k := Nat.mul_le_mul_right _ this
          linarith
        subst hd_eq
        right; exact ⟨b, ⟨hb, by omega⟩, rfl⟩
    · rintro (⟨d, hdq, b, hb, rfl⟩ | ⟨b, ⟨hb, hbr⟩, rfl⟩)
      · have hb_lt := setB_lt_M hm k hb
        have h1 : (d + 1) * M m k ≤ q * M m k := Nat.mul_le_mul_right _ hdq
        refine ⟨⟨d, lt_trans hdq hq, b, hb, rfl⟩, by linarith⟩
      · exact ⟨⟨q, hq, b, hb, rfl⟩, by omega⟩
  rw [hpart, Finset.card_union_of_disjoint]
  · rw [Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (add_right_injective _),
                 setB_card hm k, Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro d1 _ d2 _ hne
      exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
        rcases Finset.mem_image.mp hx1 with ⟨b1, hb1, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨b2, hb2, heq⟩
        have hdiv := congrArg (· / M m k) heq
        rw [mul_comm d2 (M m k), mul_comm d1 (M m k), Nat.mul_add_div hM, Nat.mul_add_div hM,
            Nat.div_eq_of_lt (setB_lt_M hm k hb2), Nat.div_eq_of_lt (setB_lt_M hm k hb1),
            add_zero, add_zero] at hdiv
        exact hne hdiv.symm
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_biUnion.mp hx1 with ⟨d, hd, hdx⟩
    rcases Finset.mem_image.mp hdx with ⟨b1, hb1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b2, hb2, heq⟩
    have hdq : d < q := Finset.mem_range.mp hd
    have h1 : (d + 1) * M m k ≤ q * M m k := Nat.mul_le_mul_right _ hdq
    have hb1_lt := setB_lt_M hm k hb1
    linarith

lemma countANat_block_odd (hm : ∀ k, 2 ≤ m k) {k n : ℕ}
    (ho : ¬ Even k) (hge : M m k ≤ n) (hlt : n < M m (k + 1)) :
    countANat m n = blockA m k := by
  rw [countANat_eq_of_lt hm hlt]
  simp only [setA, if_neg ho]
  rw [← setA_card hm k]
  congr 1
  exact Finset.filter_true_of_mem fun a ha => le_trans (le_of_lt (setA_lt_M hm k ha)) hge

/-! ### Real Counting Functions, Ratio Formula (6.1), and Upper Bound $\le 2$ -/

noncomputable def countA (m : ℕ → ℕ) (x : ℝ) : ℕ := countANat m ⌊x⌋₊
noncomputable def countB (m : ℕ → ℕ) (x : ℝ) : ℕ := countBNat m ⌊x⌋₊

/-- The ratio $A'(x) B'(x) / x$ for real $x$. -/
noncomputable def ratio (m : ℕ → ℕ) (x : ℝ) : ℝ :=
  ((countA m x : ℝ) * (countB m x : ℝ)) / x

/-- Normalized active-set counting function $F_k(t)$ on $[0, 1)$. -/
noncomputable def F (m : ℕ → ℕ) (k : ℕ) (t : ℝ) : ℝ :=
  if Even k then (countA m (t * (M m k : ℝ)) : ℝ) / (blockA m k : ℝ)
  else (countB m (t * (M m k : ℝ)) : ℝ) / (blockB m k : ℝ)

/-- Normalized active-set maximum $c_k = a_k/M_k$ ($k$ even) or $b_k/M_k$ ($k$ odd). -/
noncomputable def cSeq (m : ℕ → ℕ) (k : ℕ) : ℝ :=
  if Even k then (maxA m k : ℝ) / (M m k : ℝ)
  else (maxB m k : ℝ) / (M m k : ℝ)

lemma F_nonneg (m : ℕ → ℕ) (k : ℕ) (t : ℝ) : 0 ≤ F m k t := by
  unfold F
  split_ifs <;> positivity

lemma F_le_one (hm : ∀ k, 2 ≤ m k) (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    F m k t ≤ 1 := by
  have hM : (0 : ℝ) < (M m k : ℝ) := Nat.cast_pos.mpr (M_pos hm k)
  have hflt : ⌊t * (M m k : ℝ)⌋₊ < M m k := by
    rw [Nat.floor_lt (mul_nonneg ht0 (le_of_lt hM))]
    nlinarith
  unfold F countA countB
  split_ifs
  · have hA : (0 : ℝ) < (blockA m k : ℝ) := Nat.cast_pos.mpr (blockA_pos hm k)
    rw [div_le_one hA]
    exact_mod_cast countANat_le_blockA hm hflt
  · have hB : (0 : ℝ) < (blockB m k : ℝ) := Nat.cast_pos.mpr (blockB_pos hm k)
    rw [div_le_one hB]
    exact_mod_cast countBNat_le_blockB hm hflt

/-- Exact block ratio identity (6.1) for all real $x \in [M_k, M_{k+1})$. -/
theorem ratio_eq_block (hm : ∀ k, 2 ≤ m k) {k : ℕ} {x : ℝ}
    (hx_lo : (M m k : ℝ) ≤ x) (hx_hi : x < (M m (k + 1) : ℝ)) :
    ∃ (q : ℕ) (t : ℝ), 1 ≤ q ∧ q < m k ∧ 0 ≤ t ∧ t < 1 ∧
      x = ((q : ℝ) + t) * (M m k : ℝ) ∧
      ratio m x = ((q : ℝ) + F m k t) / ((q : ℝ) + t) := by
  have hM_pos : 0 < M m k := M_pos hm k
  have hM_rpos : (0 : ℝ) < (M m k : ℝ) := Nat.cast_pos.mpr hM_pos
  have hx0 : 0 ≤ x := le_trans (le_of_lt hM_rpos) hx_lo
  set n := ⌊x⌋₊
  have hn_lo : M m k ≤ n := Nat.le_floor hx_lo
  have hn_hi : n < M m (k + 1) := (Nat.floor_lt hx0).mpr hx_hi
  set q := n / M m k
  set r := n % M m k
  have hq1 : 1 ≤ q := Nat.div_pos hn_lo hM_pos
  have hq_lt : q < m k := by
    have : n < M m k * m k := by simpa [M, mul_comm] using hn_hi
    exact Nat.div_lt_of_lt_mul this
  have hr_lt : r < M m k := Nat.mod_lt n hM_pos
  have hqr : q * M m k + r = n := by rw [mul_comm]; exact Nat.div_add_mod n (M m k)
  set t : ℝ := x / (M m k : ℝ) - (q : ℝ)
  have hM_ne : (M m k : ℝ) ≠ 0 := ne_of_gt hM_rpos
  have hxt : x = ((q : ℝ) + t) * (M m k : ℝ) := by
    simp only [t]; field_simp [hM_ne]; ring
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hx_lt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hqM_add_r : (q : ℝ) * (M m k : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hqr
  have htM : t * (M m k : ℝ) = x - (q : ℝ) * (M m k : ℝ) := by linarith [hxt]
  have ht0 : 0 ≤ t := by
    have : 0 ≤ t * (M m k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
    exact nonneg_of_mul_nonneg_left this hM_rpos
  have ht1 : t < 1 := by
    have hr1 : (r : ℝ) + 1 ≤ (M m k : ℝ) := by exact_mod_cast hr_lt
    have : t * (M m k : ℝ) < (M m k : ℝ) := by linarith
    nlinarith
  have hfloor_tM : ⌊t * (M m k : ℝ)⌋₊ = r := by
    rw [Nat.floor_eq_iff (mul_nonneg ht0 (le_of_lt hM_rpos))]
    constructor <;> linarith
  refine ⟨q, t, hq1, hq_lt, ht0, ht1, hxt, ?_⟩
  have hAB : (blockA m k : ℝ) * (blockB m k : ℝ) = (M m k : ℝ) := by
    exact_mod_cast blockA_mul_blockB k
  have hA_ne : (blockA m k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (blockA_pos hm k))
  have hB_ne : (blockB m k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (blockB_pos hm k))
  have hqt_pos : (0 : ℝ) < (q : ℝ) + t := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith
  have hqt_ne : (q : ℝ) + t ≠ 0 := ne_of_gt hqt_pos
  unfold ratio F countA countB
  rw [hfloor_tM]
  change ((countANat m n : ℝ) * (countBNat m n : ℝ)) / x = _
  rw [hxt]
  split_ifs with he
  · have hcA : countANat m n = q * blockA m k + countANat m r := by
      rw [← hqr]; exact countANat_block_even hm he hq_lt hr_lt
    have hcB : countBNat m n = blockB m k := countBNat_block_even hm he hn_lo hn_hi
    rw [hcA, hcB]
    push_cast
    rw [← hAB]
    field_simp [hA_ne, hB_ne, hqt_ne]
  · have hcB : countBNat m n = q * blockB m k + countBNat m r := by
      rw [← hqr]; exact countBNat_block_odd hm he hq_lt hr_lt
    have hcA : countANat m n = blockA m k := countANat_block_odd hm he hn_lo hn_hi
    rw [hcA, hcB]
    push_cast
    rw [← hAB]
    field_simp [hA_ne, hB_ne, hqt_ne]

lemma exists_block_of_ge_one (hm : ∀ k, 2 ≤ m k) {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, (M m k : ℝ) ≤ x ∧ x < (M m (k + 1) : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hex : ∃ k : ℕ, x < (M m k : ℝ) := by
    refine ⟨⌊x⌋₊ + 1, ?_⟩
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : ⌊x⌋₊ + 1 ≤ M m (⌊x⌋₊ + 1) := lt_M_succ hm ⌊x⌋₊
    have h2r : (⌊x⌋₊ : ℝ) + 1 ≤ (M m (⌊x⌋₊ + 1) : ℝ) := by exact_mod_cast h2
    linarith
  classical
  set k1 := Nat.find hex
  have hk1_lt : x < (M m k1 : ℝ) := Nat.find_spec hex
  have hk1_pos : 0 < k1 := by
    by_contra h0
    have hk0 : k1 = 0 := by omega
    rw [hk0, M] at hk1_lt
    simp at hk1_lt
    linarith
  refine ⟨k1 - 1, ?_, ?_⟩
  · have hnot : ¬ (x < (M m (k1 - 1) : ℝ)) := Nat.find_min hex (by omega)
    linarith
  · rwa [Nat.sub_add_cancel hk1_pos]

lemma ratio_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ ratio m x := by
  unfold ratio
  positivity

/-- Proposition B, Part 1: $A'(x) B'(x) / x \le 2$ for every real $x \ge 1$. -/
theorem ratio_le_two (hm : ∀ k, 2 ≤ m k) {x : ℝ} (hx : 1 ≤ x) : ratio m x ≤ 2 := by
  rcases exists_block_of_ge_one hm hx with ⟨k, hlo, hhi⟩
  rcases ratio_eq_block hm hlo hhi with ⟨q, t, hq1, _, ht0, ht1, _, hrat⟩
  rw [hrat]
  have hF1 : F m k t ≤ 1 := F_le_one hm k ht0 ht1
  have hq_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hden : (0 : ℝ) < (q : ℝ) + t := by linarith
  rw [div_le_iff₀ hden]
  linarith

lemma ratio_isBoundedUnder (hm : ∀ k, 2 ≤ m k) :
    IsBoundedUnder (· ≤ ·) atTop (ratio m) := by
  refine ⟨2, ?_⟩
  rw [eventually_map, eventually_atTop]
  exact ⟨1, fun x hx => ratio_le_two hm hx⟩

lemma ratio_isCoboundedUnder :
    IsCoboundedUnder (· ≤ ·) atTop (ratio m) := by
  refine ⟨0, fun b hb => ?_⟩
  rw [eventually_map, eventually_atTop] at hb
  rcases hb with ⟨X, hX⟩
  have h1 : 0 ≤ ratio m (max 1 X) := ratio_nonneg (le_max_left 1 X)
  have h2 : ratio m (max 1 X) ≤ b := hX (max 1 X) (le_max_right 1 X)
  linarith

theorem limsup_ratio_le_two (hm : ∀ k, 2 ≤ m k) :
    Filter.limsup (ratio m) atTop ≤ 2 := by
  refine Filter.limsup_le_of_le (ratio_isCoboundedUnder (m := m)) ?_
  rw [eventually_atTop]
  exact ⟨1, fun x hx => ratio_le_two hm hx⟩

/-! ### Exact Recurrence (6.2), Evaluation at $x_k$ (6.3), and Chen's Conjecture $\ge 3/2$ -/

lemma cSeq_nonneg (m : ℕ → ℕ) (k : ℕ) : 0 ≤ cSeq m k := by
  unfold cSeq
  split_ifs <;> positivity

lemma cSeq_lt_one (hm : ∀ k, 2 ≤ m k) (k : ℕ) : cSeq m k < 1 := by
  have hM : (0 : ℝ) < (M m k : ℝ) := Nat.cast_pos.mpr (M_pos hm k)
  have hsum := maxA_add_maxB hm k
  have hMp := M_pos hm k
  unfold cSeq
  split_ifs
  · rw [div_lt_one hM]; exact_mod_cast (show maxA m k < M m k by omega)
  · rw [div_lt_one hM]; exact_mod_cast (show maxB m k < M m k by omega)

/-- Exact recurrence (6.2): $c_{k+1} = (1 - c_k - 1 / M_k) / m_k$ for all $k \ge 0$. -/
theorem cSeq_recurrence (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    cSeq m (k + 1) = (1 - cSeq m k - 1 / (M m k : ℝ)) / (m k : ℝ) := by
  have hM_pos : 0 < M m k := M_pos hm k
  have hM_ne : (M m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmk_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm k; omega)
  have hsum : (maxA m k : ℝ) + (maxB m k : ℝ) = (M m k : ℝ) - 1 := by
    have h := maxA_add_maxB hm k
    have h1 : maxA m k + maxB m k + 1 = M m k := by omega
    have h1r : (maxA m k : ℝ) + (maxB m k : ℝ) + 1 = (M m k : ℝ) := by exact_mod_cast h1
    linarith
  unfold cSeq
  by_cases he : Even k
  · have hodd : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
    simp only [if_pos he, if_neg hodd, maxB, M]
    push_cast
    field_simp [hM_ne, hmk_ne]
    linarith
  · have hev : Even (k + 1) := by rwa [Nat.even_add_one]
    simp only [if_neg he, if_pos hev, maxA, M]
    push_cast
    field_simp [hM_ne, hmk_ne]
    linarith

/-- Exact evaluation (6.3): at $x_k = (1 + c_k) M_k$, $A'(x_k) B'(x_k) / x_k = 2 / (1 + c_k)$. -/
theorem ratio_at_xk (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    ratio m ((1 + cSeq m k) * (M m k : ℝ)) = 2 / (1 + cSeq m k) := by
  have hM_pos : 0 < M m k := M_pos hm k
  have hM_rpos : (0 : ℝ) < (M m k : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_ne : (M m k : ℝ) ≠ 0 := ne_of_gt hM_rpos
  have hc0 : 0 ≤ cSeq m k := cSeq_nonneg m k
  have hc1 : cSeq m k < 1 := cSeq_lt_one hm k
  have hmk : (2 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hm k
  have hx_lo : (M m k : ℝ) ≤ (1 + cSeq m k) * (M m k : ℝ) := by nlinarith
  have hx_hi : (1 + cSeq m k) * (M m k : ℝ) < (M m (k + 1) : ℝ) := by
    simp only [M]; push_cast; nlinarith
  have hAB : (blockA m k : ℝ) * (blockB m k : ℝ) = (M m k : ℝ) := by
    exact_mod_cast blockA_mul_blockB k
  have h1c_ne : (1 : ℝ) + cSeq m k ≠ 0 := by linarith
  by_cases he : Even k
  · have hcM : (1 + cSeq m k) * (M m k : ℝ) = ((M m k + maxA m k : ℕ) : ℝ) := by
      unfold cSeq; simp only [if_pos he]; push_cast; field_simp [hM_ne]
    have hfl : ⌊(1 + cSeq m k) * (M m k : ℝ)⌋₊ = 1 * M m k + maxA m k := by
      rw [hcM, Nat.floor_natCast, one_mul]
    have hmax_lt : maxA m k < M m k := by have := maxA_add_maxB hm k; omega
    have hn_lo : M m k ≤ 1 * M m k + maxA m k := by omega
    have hn_hi : 1 * M m k + maxA m k < M m (k + 1) := by
      simp only [M]; have := hm k; nlinarith
    have hcA : countANat m (1 * M m k + maxA m k) = 2 * blockA m k := by
      rw [countANat_block_even hm he (by have := hm k; omega) hmax_lt, countANat_maxA hm k]
      ring
    have hcB : countBNat m (1 * M m k + maxA m k) = blockB m k :=
      countBNat_block_even hm he hn_lo hn_hi
    unfold ratio countA countB
    rw [hfl, hcA, hcB]
    push_cast
    rw [mul_assoc, hAB]
    field_simp [hM_ne, h1c_ne]
  · have hcM : (1 + cSeq m k) * (M m k : ℝ) = ((M m k + maxB m k : ℕ) : ℝ) := by
      unfold cSeq; simp only [if_neg he]; push_cast; field_simp [hM_ne]
    have hfl : ⌊(1 + cSeq m k) * (M m k : ℝ)⌋₊ = 1 * M m k + maxB m k := by
      rw [hcM, Nat.floor_natCast, one_mul]
    have hmax_lt : maxB m k < M m k := by have := maxA_add_maxB hm k; omega
    have hn_lo : M m k ≤ 1 * M m k + maxB m k := by omega
    have hn_hi : 1 * M m k + maxB m k < M m (k + 1) := by
      simp only [M]; have := hm k; nlinarith
    have hcB : countBNat m (1 * M m k + maxB m k) = 2 * blockB m k := by
      rw [countBNat_block_odd hm he (by have := hm k; omega) hmax_lt, countBNat_maxB hm k]
      ring
    have hcA : countANat m (1 * M m k + maxB m k) = blockA m k :=
      countANat_block_odd hm he hn_lo hn_hi
    unfold ratio countA countB
    rw [hfl, hcA, hcB]
    push_cast
    have hmul : (blockA m k : ℝ) * (2 * (blockB m k : ℝ)) = 2 * (M m k : ℝ) := by
      linarith [hAB]
    rw [hmul]
    field_simp [hM_ne, h1c_ne]

lemma exists_M_ge (hm : ∀ k, 2 ≤ m k) (X : ℝ) : ∃ k : ℕ, X ≤ (M m k : ℝ) := by
  refine ⟨Nat.ceil (max X 0) + 1, ?_⟩
  have h1 : X ≤ (Nat.ceil (max X 0) : ℝ) := le_trans (le_max_left X 0) (Nat.le_ceil _)
  have h2 : Nat.ceil (max X 0) ≤ M m (Nat.ceil (max X 0) + 1) :=
    le_of_lt (lt_M_succ hm _)
  have h2r : (Nat.ceil (max X 0) : ℝ) ≤ (M m (Nat.ceil (max X 0) + 1) : ℝ) := by
    exact_mod_cast h2
  linarith

/-- **Proposition B, Part 2 (Chen's Conjecture):** $\limsup_{x\to\infty} A'(x) B'(x) / x \ge 3/2$. -/
theorem chen_lower_bound (hm : ∀ k, 2 ≤ m k) :
    (3 / 2 : ℝ) ≤ Filter.limsup (ratio m) atTop := by
  by_contra hlt
  push Not at hlt
  have hev := Filter.eventually_lt_of_limsup_lt hlt (ratio_isBoundedUnder hm)
  rw [eventually_atTop] at hev
  rcases hev with ⟨X0, hX0⟩
  rcases exists_M_ge hm X0 with ⟨k0, hk0⟩
  have h_for_ge : ∀ k ≥ k0, (1 / 3 : ℝ) < cSeq m k := by
    intro k hk
    have hMk : X0 ≤ (M m k : ℝ) := le_trans hk0 (by exact_mod_cast M_mono hm hk)
    have hxk : X0 ≤ (1 + cSeq m k) * (M m k : ℝ) := by
      have := cSeq_nonneg m k
      have : (0 : ℝ) < (M m k : ℝ) := Nat.cast_pos.mpr (M_pos hm k)
      nlinarith
    have hrat := hX0 _ hxk
    rw [ratio_at_xk hm k] at hrat
    have h1c : 0 < 1 + cSeq m k := by linarith [cSeq_nonneg m k]
    rw [div_lt_iff₀ h1c] at hrat
    linarith
  have hc0 := h_for_ge k0 (le_refl k0)
  have hc1 := h_for_ge (k0 + 1) (Nat.le_succ k0)
  have hrec := cSeq_recurrence hm k0
  have hmk : (2 : ℝ) ≤ (m k0 : ℝ) := by exact_mod_cast hm k0
  have hmk_pos : (0 : ℝ) < (m k0 : ℝ) := by linarith
  have hM_pos : (0 : ℝ) < (M m k0 : ℝ) := Nat.cast_pos.mpr (M_pos hm k0)
  have h1M_pos : (0 : ℝ) < 1 / (M m k0 : ℝ) := by positivity
  have hmul : (m k0 : ℝ) * cSeq m (k0 + 1) = 1 - cSeq m k0 - 1 / (M m k0 : ℝ) := by
    rw [hrec]; field_simp [ne_of_gt hmk_pos]
  nlinarith

/-! ### Exact Functional Recurrence (6.4), Inductive Bound (6.5), and Exclusion of $(3/2, 8/5)$ -/

/-- Functional recurrence (6.4) when $m_k = m_{k+1} = 2$. -/
theorem F_recurrence_two (hm : ∀ k, 2 ≤ m k) {k : ℕ}
    (hmk : m k = 2) (hmk1 : m (k + 1) = 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (t < 1 / 4 → F m (k + 2) t = (1 / 2 : ℝ) * F m k (4 * t)) ∧
    (1 / 4 ≤ t → t < 1 / 2 → F m (k + 2) t = 1 / 2 + (1 / 2 : ℝ) * F m k (4 * t - 1)) ∧
    (1 / 2 ≤ t → F m (k + 2) t = 1) := by
  have hM_pos : 0 < M m k := M_pos hm k
  have hM_rpos : (0 : ℝ) < (M m k : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM1 : M m (k + 1) = 2 * M m k := by simp [M, hmk]
  have hM2 : M m (k + 2) = 4 * M m k := by simp [M, hmk1, hmk]; ring
  have hM2r : (M m (k + 2) : ℝ) = 4 * (M m k : ℝ) := by exact_mod_cast hM2
  have hev2 : Even (k + 2) ↔ Even k := by
    rw [Nat.even_add_one, Nat.even_add_one, not_not]
  by_cases he : Even k
  · have hodd1 : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
    have he2 : Even (k + 2) := hev2.mpr he
    have hbA1 : blockA m (k + 1) = 2 * blockA m k := by simp [blockA, he, hmk]
    have hbA2 : blockA m (k + 2) = 2 * blockA m k := by
      rw [blockA, if_neg hodd1, hbA1]
    have hbA_ne : (blockA m k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (blockA_pos hm k))
    refine ⟨fun h14 => ?_, fun h14 h12 => ?_, fun h12 => ?_⟩
    · unfold F
      simp only [if_pos he2, if_pos he, hbA2, hM2r]
      have harg : t * (4 * (M m k : ℝ)) = 4 * t * (M m k : ℝ) := by ring
      rw [harg]
      push_cast
      ring
    · unfold F countA
      simp only [if_pos he2, if_pos he, hbA2, hM2r]
      set r := ⌊(4 * t - 1) * (M m k : ℝ)⌋₊
      have hr_lt : r < M m k := by
        rw [Nat.floor_lt (by nlinarith)]
        nlinarith
      have hfl : ⌊t * (4 * (M m k : ℝ))⌋₊ = 1 * M m k + r := by
        rw [Nat.floor_eq_iff (by nlinarith)]
        have hr_le : (r : ℝ) ≤ (4 * t - 1) * (M m k : ℝ) := Nat.floor_le (by nlinarith)
        have hr_gt : (4 * t - 1) * (M m k : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
        push_cast
        constructor <;> linarith
      rw [hfl, countANat_block_even hm he (by omega) hr_lt]
      push_cast
      field_simp [hbA_ne]
    · unfold F countA
      simp only [if_pos he2, hbA2, hM2r]
      have hn_lo : M m (k + 1) ≤ ⌊t * (4 * (M m k : ℝ))⌋₊ := by
        rw [hM1]
        exact Nat.le_floor (by push_cast; nlinarith)
      have hn_hi : ⌊t * (4 * (M m k : ℝ))⌋₊ < M m (k + 2) := by
        rw [Nat.floor_lt (by nlinarith), hM2r]
        nlinarith
      rw [countANat_block_odd hm hodd1 hn_lo hn_hi, hbA1]
      push_cast
      field_simp [hbA_ne]
  · have he1 : Even (k + 1) := by rwa [Nat.even_add_one]
    have hodd2 : ¬ Even (k + 2) := fun h => he (hev2.mp h)
    have hbB1 : blockB m (k + 1) = 2 * blockB m k := by simp [blockB, he, hmk]
    have hbB2 : blockB m (k + 2) = 2 * blockB m k := by
      rw [blockB, if_pos he1, hbB1]
    have hbB_ne : (blockB m k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (blockB_pos hm k))
    refine ⟨fun h14 => ?_, fun h14 h12 => ?_, fun h12 => ?_⟩
    · unfold F
      simp only [if_neg hodd2, if_neg he, hbB2, hM2r]
      have harg : t * (4 * (M m k : ℝ)) = 4 * t * (M m k : ℝ) := by ring
      rw [harg]
      push_cast
      ring
    · unfold F countB
      simp only [if_neg hodd2, if_neg he, hbB2, hM2r]
      set r := ⌊(4 * t - 1) * (M m k : ℝ)⌋₊
      have hr_lt : r < M m k := by
        rw [Nat.floor_lt (by nlinarith)]
        nlinarith
      have hfl : ⌊t * (4 * (M m k : ℝ))⌋₊ = 1 * M m k + r := by
        rw [Nat.floor_eq_iff (by nlinarith)]
        have hr_le : (r : ℝ) ≤ (4 * t - 1) * (M m k : ℝ) := Nat.floor_le (by nlinarith)
        have hr_gt : (4 * t - 1) * (M m k : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
        push_cast
        constructor <;> linarith
      rw [hfl, countBNat_block_odd hm he (by omega) hr_lt]
      push_cast
      field_simp [hbB_ne]
    · unfold F countB
      simp only [if_neg hodd2, hbB2, hM2r]
      have hn_lo : M m (k + 1) ≤ ⌊t * (4 * (M m k : ℝ))⌋₊ := by
        rw [hM1]
        exact Nat.le_floor (by push_cast; nlinarith)
      have hn_hi : ⌊t * (4 * (M m k : ℝ))⌋₊ < M m (k + 2) := by
        rw [Nat.floor_lt (by nlinarith), hM2r]
        nlinarith
      rw [countBNat_block_even hm he1 hn_lo hn_hi, hbB1]
      push_cast
      field_simp [hbB_ne]

/-- Inductive bound (6.5): if $m_k = 2$ for all $k \ge k_1$, then for all $j \ge 0$ and $t \in [0, 1)$,
$F_{k_1 + j}(t) \le \frac{1}{2} + \frac{3}{2} t + 2^{-\lfloor j / 2 \rfloor - 1}$. -/
theorem F_bound_eventually_two (hm : ∀ k, 2 ≤ m k) {k1 : ℕ}
    (htwo : ∀ k ≥ k1, m k = 2) :
    ∀ j : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      F m (k1 + j) t ≤ 1 / 2 + (3 / 2 : ℝ) * t + (1 / 2 : ℝ) ^ (j / 2 + 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro t ht0 ht1
    by_cases hj : j < 2
    · have hdiv : j / 2 = 0 := Nat.div_eq_of_lt hj
      rw [hdiv]
      have hF1 : F m (k1 + j) t ≤ 1 := F_le_one hm (k1 + j) ht0 ht1
      norm_num
      linarith
    · set j0 := j - 2
      have hj_eq : j = j0 + 2 := by omega
      have hdiv : j / 2 = j0 / 2 + 1 := by omega
      rw [hdiv, hj_eq, ← Nat.add_assoc]
      have hrec := F_recurrence_two hm (htwo (k1 + j0) (by omega))
        (htwo (k1 + j0 + 1) (by omega)) ht0 ht1
      have heps_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j0 / 2 + 2) := by positivity
      by_cases h14 : t < 1 / 4
      · rw [hrec.1 h14]
        have hF1 : F m (k1 + j0) (4 * t) ≤ 1 := F_le_one hm (k1 + j0) (by linarith) (by linarith)
        linarith
      · by_cases h13 : t ≤ 1 / 3
        · rw [hrec.2.1 (by linarith) (by linarith)]
          have hIH := ih j0 (by omega) (4 * t - 1) (by linarith) (by linarith)
          have hpow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j0 / 2 + 1) = (1 / 2 : ℝ) ^ (j0 / 2 + 2) := by
            rw [← pow_succ']
          linarith
        · have hF1 : F m (k1 + j0 + 2) t ≤ 1 := F_le_one hm (k1 + j0 + 2) ht0 ht1
          linarith

/-- **Proposition B, Part 3 (Exclusion of $(3/2, 8/5)$ — van Doorn–Liu–Tang Conjecture):**
If $\limsup_{x \to \infty} A'(x) B'(x) / x < 8/5$, then necessarily
$\limsup_{x \to \infty} A'(x) B'(x) / x = 3/2$. -/
theorem limsup_eq_three_halves_of_lt_eight_fifths (hm : ∀ k, 2 ≤ m k)
    (hlt : Filter.limsup (ratio m) atTop < 8 / 5) :
    Filter.limsup (ratio m) atTop = 3 / 2 := by
  have hev := Filter.eventually_lt_of_limsup_lt hlt (ratio_isBoundedUnder hm)
  rw [eventually_atTop] at hev
  rcases hev with ⟨X0, hX0⟩
  rcases exists_M_ge hm X0 with ⟨k1, hk1⟩
  have hc_gt : ∀ k ≥ k1, (1 / 4 : ℝ) < cSeq m k := by
    intro k hk
    have hMk : X0 ≤ (M m k : ℝ) := le_trans hk1 (by exact_mod_cast M_mono hm hk)
    have hxk : X0 ≤ (1 + cSeq m k) * (M m k : ℝ) := by
      have := cSeq_nonneg m k
      have : (0 : ℝ) < (M m k : ℝ) := Nat.cast_pos.mpr (M_pos hm k)
      nlinarith
    have hrat := hX0 _ hxk
    rw [ratio_at_xk hm k] at hrat
    have h1c : 0 < 1 + cSeq m k := by linarith [cSeq_nonneg m k]
    rw [div_lt_iff₀ h1c] at hrat
    linarith
  have htwo : ∀ k ≥ k1, m k = 2 := by
    intro k hk
    have hc0 := hc_gt k hk
    have hc1 := hc_gt (k + 1) (by omega)
    have hrec := cSeq_recurrence hm k
    have hmk_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (by have := hm k; omega)
    have hM_pos : (0 : ℝ) < (M m k : ℝ) := Nat.cast_pos.mpr (M_pos hm k)
    have h1M_pos : (0 : ℝ) < 1 / (M m k : ℝ) := by positivity
    have hmul : (m k : ℝ) * cSeq m (k + 1) = 1 - cSeq m k - 1 / (M m k : ℝ) := by
      rw [hrec]; field_simp [ne_of_gt hmk_pos]
    have hmk_lt3 : (m k : ℝ) < 3 := by nlinarith
    have hmk_lt3_nat : m k < 3 := by exact_mod_cast hmk_lt3
    have hmk_ge2 := hm k
    omega
  -- Prove limsup ≤ 3/2 + (1/2)^(r+1) for every r : ℕ
  have hle_eps : ∀ r : ℕ, Filter.limsup (ratio m) atTop ≤ 3 / 2 + (1 / 2 : ℝ) ^ (r + 1) := by
    intro r
    refine Filter.limsup_le_of_le (ratio_isCoboundedUnder (m := m)) ?_
    rw [eventually_atTop]
    refine ⟨(M m (k1 + 2 * r) : ℝ), fun x hx => ?_⟩
    have hx1 : 1 ≤ x := by
      have : 1 ≤ M m (k1 + 2 * r) := M_pos hm _
      have : (1 : ℝ) ≤ (M m (k1 + 2 * r) : ℝ) := by exact_mod_cast this
      linarith
    rcases exists_block_of_ge_one hm hx1 with ⟨k, hlo, hhi⟩
    have hk_ge : k1 + 2 * r ≤ k := by
      by_contra hlt_k
      have hle_k : k + 1 ≤ k1 + 2 * r := by omega
      have hMle : (M m (k + 1) : ℝ) ≤ (M m (k1 + 2 * r) : ℝ) := by
        exact_mod_cast M_mono hm hle_k
      linarith
    rcases ratio_eq_block hm hlo hhi with ⟨q, t, hq1, hq_lt, ht0, ht1, _, hrat⟩
    have hmk2 : m k = 2 := htwo k (by omega)
    have hq_eq1 : q = 1 := by omega
    rw [hrat, hq_eq1]
    set j := k - k1
    have hk_eq : k = k1 + j := by omega
    have hj_ge : 2 * r ≤ j := by omega
    have hF_le := F_bound_eventually_two hm htwo j t ht0 ht1
    rw [← hk_eq] at hF_le
    have hpow_le : (1 / 2 : ℝ) ^ (j / 2 + 1) ≤ (1 / 2 : ℝ) ^ (r + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h1t_pos : (0 : ℝ) < 1 + t := by linarith
    have heps_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 1) := by positivity
    push_cast
    rw [div_le_iff₀ h1t_pos]
    nlinarith
  have hle : Filter.limsup (ratio m) atTop ≤ 3 / 2 := by
    by_contra hgt
    push Not at hgt
    set δ := Filter.limsup (ratio m) atTop - 3 / 2
    have hδ_def : δ = Filter.limsup (ratio m) atTop - 3 / 2 := rfl
    have hδ : 0 < δ := by linarith
    set r := Nat.ceil (1 / δ) + 1
    have hpow_lt : (1 / 2 : ℝ) ^ (r + 1) < δ := by
      have h2r : (r : ℝ) < (2 : ℝ) ^ (r + 1) := by
        have h0 : r < 2 ^ r := Nat.lt_two_pow_self
        have h1 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
        have h2 : r < 2 ^ (r + 1) := lt_of_lt_of_le h0 h1
        exact_mod_cast h2
      have h1δ : 1 / δ < (r : ℝ) := by
        have := Nat.le_ceil (1 / δ)
        push_cast [r]
        linarith
      have hinv : (1 / 2 : ℝ) ^ (r + 1) = 1 / ((2 : ℝ) ^ (r + 1)) := by
        rw [one_div_pow]
      rw [hinv]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
      rw [div_lt_iff₀ hpos2]
      have h1 : 1 < δ * (r : ℝ) := by
        have := (div_lt_iff₀ hδ).mp h1δ
        linarith
      nlinarith
    have := hle_eps r
    linarith
  exact le_antisymm hle (chen_lower_bound hm)

/-- **Combined Main Theorem of Proposition B:**
For every radix sequence $m : \mathbb{N} \to \mathbb{N}$ with $m_k \ge 2$,
$\limsup_{x \to \infty} \frac{A'(x) B'(x)}{x} \in \bigl\{\frac{3}{2}\bigr\} \cup \bigl[\frac{8}{5}, 2\bigr]$. -/
theorem spectral_gap_perfect (hm : ∀ k, 2 ≤ m k) :
    Filter.limsup (ratio m) atTop = 3 / 2 ∨
      ((8 / 5 : ℝ) ≤ Filter.limsup (ratio m) atTop ∧
       Filter.limsup (ratio m) atTop ≤ 2) := by
  by_cases h : Filter.limsup (ratio m) atTop < 8 / 5
  · left; exact limsup_eq_three_halves_of_lt_eight_fifths hm h
  · right; exact ⟨le_of_not_gt h, limsup_ratio_le_two hm⟩

end MixedRadix

end AlmostPerfect

