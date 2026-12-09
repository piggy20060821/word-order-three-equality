import Mathlib.Data.Nat.Dist
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.Tuple.Sort

/-! Complete single-file proof by Su xinping. Target: Lean and mathlib v4.36.0. -/

-- WordOrder/Base.lean
/-! The six positions are the cyclic order SVO, SOV, OSV, OVS, VOS, VSO. -/
namespace WordOrder

open scoped BigOperators

abbrev V := Fin 6

def distN (i j : V) : ℕ :=
  min (i.val.dist j.val) (6 - i.val.dist j.val)

noncomputable def D (p : V → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * p j * (distN i j : ℝ)

/-- The uniform-relabeling mean in closed form. See `random_mean_eq`. -/
noncomputable def R (p : V → ℝ) : ℝ :=
  (9/5 : ℝ) * ((∑ i, p i)^2 - ∑ i, (p i)^2)

noncomputable def L (p : V → ℝ) : ℝ :=
  ((Finset.univ : Finset (Equiv.Perm V)).image (fun (σ : Equiv.Perm V) => D (p ∘ σ))).min'
    (Finset.univ_nonempty.image _)

theorem L_le (p : V → ℝ) (σ : Equiv.Perm V) : L p ≤ D (p ∘ σ) := by
  unfold L
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩

theorem le_L (p : V → ℝ) (c : ℝ) (h : ∀ σ : Equiv.Perm V, c ≤ D (p ∘ σ)) :
    c ≤ L p := by
  unfold L
  apply Finset.le_min'
  intro y hy
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hy
  exact h σ

noncomputable def omega (p : V → ℝ) : ℝ := (R p - D p) / (R p - L p)

end WordOrder

-- WordOrder/Syntax.lean
/-! Concrete interpretation of the six vertices as orders of three constituents. -/
namespace WordOrder

/-- Positions of (subject, verb, object), in that order, in each of the six words
SVO, SOV, OSV, OVS, VOS, VSO. -/
def positions (v : V) : Fin 3 → Fin 3 :=
  (![![0, 1, 2], ![0, 2, 1], ![1, 2, 0],
     ![2, 1, 0], ![2, 0, 1], ![1, 0, 2]] : Fin 6 → Fin 3 → Fin 3) v

/-- Kendall distance is the number of pairs of constituents in opposite order. -/
def inversionDistance (v w : V) : ℕ :=
  ∑ a : Fin 3, ∑ b : Fin 3,
    if a < b ∧ (decide (positions v a < positions v b) !=
                 decide (positions w a < positions w b)) = true then 1 else 0

theorem distance_is_inversion_count : ∀ v w : V, distN v w = inversionDistance v w := by
  decide

theorem positions_are_permutations : ∀ v : V, Function.Bijective (positions v) := by
  decide

theorem positions_distinguish_orders : Function.Injective positions := by
  decide

theorem all_orders_represented (σ : Equiv.Perm (Fin 3)) : ∃ v : V, positions v = σ := by
  revert σ
  decide

/-- One adjacent swap is exactly one inverted pair on the six listed orders. -/
inductive SwapPath : V → V → ℕ → Prop where
  | stay (v : V) : SwapPath v v 0
  | step {v u w : V} {n : ℕ} :
      inversionDistance v u = 1 → SwapPath u w n → SwapPath v w (n + 1)

private theorem zero_iff_same : ∀ v w : V, distN v w = 0 ↔ v = w := by decide

private theorem step_bound : ∀ v u w : V, inversionDistance v u = 1 →
    distN v w ≤ distN u w + 1 := by decide

private theorem step_toward : ∀ v w : V, v ≠ w →
    ∃ u : V, inversionDistance v u = 1 ∧ distN u w + 1 = distN v w := by decide

theorem path_lower_bound {v w : V} {n : ℕ} (h : SwapPath v w n) : distN v w ≤ n := by
  induction h with
  | stay v => exact Nat.le_of_eq ((zero_iff_same v v).2 rfl)
  | @step v u w n he _ ih => exact (step_bound v u w he).trans (Nat.succ_le_succ ih)

private theorem path_to_distance (n : ℕ) :
    ∀ v w : V, distN v w = n → SwapPath v w n := by
  induction n with
  | zero =>
    intro v w h
    obtain rfl := (zero_iff_same v w).1 h
    exact .stay _
  | succ n ih =>
    intro v w h
    have hn : v ≠ w := by
      intro he
      have hz := (zero_iff_same v w).2 he
      omega
    obtain ⟨u, hu, hd⟩ := step_toward v w hn
    exact .step hu (ih u w (by omega))

/-- The cycle distance used in D is the fewest adjacent interchanges. -/
theorem distance_is_shortest (v w : V) : IsLeast {n : ℕ | SwapPath v w n} (distN v w) :=
  ⟨path_to_distance _ _ _ rfl, fun _ h => path_lower_bound h⟩

end WordOrder

-- WordOrder/Layers.lean
namespace WordOrder

open scoped BigOperators
open Finset

/-- Rank-to-position map for the fixed arrangement 0, 1, 5, 2, 4, 3. -/
def refOrder : Equiv.Perm V :=
  (Equiv.swap (2 : V) 5).trans (Equiv.swap 2 3)

/-- Sum of distances between two prefixes in the same rank ordering. -/
def costN (σ : Equiv.Perm V) (a b : V) : ℕ :=
  ∑ x : V, ∑ y : V, if x ≤ a ∧ y ≤ b then distN (σ x) (σ y) else 0

/-- Number of off-diagonal ordered pairs in a pair of prefixes. -/
def offN (a b : V) : ℕ :=
  ∑ x : V, ∑ y : V, if (x ≤ a ∧ y ≤ b) ∧ x ≠ y then 1 else 0

private def rankPrefix (a : V) : Finset V := univ.filter (· ≤ a)

private def prefixPositions (σ : Equiv.Perm V) (a : V) : Finset V :=
  (rankPrefix a).map σ.toEmbedding

private def pairCost (s t : Finset V) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ t, distN x y

private theorem positions_cost (σ : Equiv.Perm V) (a b : V) :
    pairCost (prefixPositions σ a) (prefixPositions σ b) = costN σ a b := by
  simp only [pairCost, prefixPositions, rankPrefix, Finset.sum_map, Equiv.coe_toEmbedding,
    Finset.sum_filter, costN]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ≤ a <;> simp [hx]

/-- Convert the (nonzero) size of a prefix to its last rank. -/
private def endRank (k : ℕ) : V := ⟨min (k - 1) 5, by omega⟩

private theorem rank_of_size (σ : Equiv.Perm V) (a : V) :
    endRank (prefixPositions σ a).card = a := by
  simp only [prefixPositions, Finset.card_map]
  exact (by decide : ∀ a : V, endRank (rankPrefix a).card = a) a

private theorem comparable (σ : Equiv.Perm V) (a b : V) :
    prefixPositions σ a ⊆ prefixPositions σ b ∨ prefixPositions σ b ⊆ prefixPositions σ a := by
  have mono : Monotone (prefixPositions σ) := by
    intro i j hij
    apply (Finset.map_subset_map (f := σ.toEmbedding)).2
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hx).2 hij⟩
  exact (le_total a b).imp (fun h => mono h) (fun h => mono h)

/-- Largest sum of distances for two nested, nonempty subsets, indexed by size minus one. -/
private def maxPair (a b : V) : ℕ :=
  let i := min a.val b.val
  let j := max a.val b.val
  match i, j with
  | 0, 0 => 0 | 0, 1 => 3 | 0, 2 => 5 | 0, 3 => 7 | 0, 4 => 8 | 0, 5 => 9
  | 1, 1 => 6 | 1, 2 => 9 | 1, 3 => 12 | 1, 4 => 16 | 1, 5 => 18
  | 2, 2 => 12 | 2, 3 => 18 | 2, 4 => 23 | 2, 5 => 27
  | 3, 3 => 24 | 3, 4 => 30 | 3, 5 => 36
  | 4, 4 => 36 | 4, 5 => 45
  | 5, 5 => 54
  | _, _ => 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem maxPair_bound :
    ∀ s t : Finset V, (s ⊆ t ∨ t ⊆ s) →
      pairCost s t ≤ maxPair (endRank s.card) (endRank t.card) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ref_bound :
    ∀ a b : V, 2 * maxPair a b + 3 * costN refOrder a b ≤ 9 * offN a b := by decide +kernel

/-- Coefficient inequality for every pair of layers, in either order. -/
theorem layer_bound (σ : Equiv.Perm V) (a b : V) :
    2 * costN σ a b + 3 * costN refOrder a b ≤ 9 * offN a b := by
  have h := maxPair_bound _ _ (comparable σ a b)
  simp only [positions_cost, rank_of_size] at h
  have h' := ref_bound a b
  omega

end WordOrder

-- WordOrder/Bound.lean
namespace WordOrder

open scoped BigOperators

noncomputable section

private def mark (x a : V) : ℝ := if x ≤ a then 1 else 0

/-- The differences of consecutive ranked weights, including the smallest weight. -/
private def gaps (s : V → ℝ) (a : V) : ℝ :=
  match a.val with
  | 0 => s 0 - s 1
  | 1 => s 1 - s 2
  | 2 => s 2 - s 3
  | 3 => s 3 - s 4
  | 4 => s 4 - s 5
  | _ => s 5

private lemma gaps_nonneg (s : V → ℝ) (hs : Antitone s) (h₀ : ∀ i, 0 ≤ s i) :
    ∀ a, 0 ≤ gaps s a := by
  intro a
  fin_cases a <;> simp [gaps]
  all_goals first | exact h₀ _ | exact hs (by decide)

private lemma gaps_sum (s : V → ℝ) (x : V) :
    s x = ∑ a, gaps s a * mark x a := by
  fin_cases x <;> norm_num [gaps, mark, Fin.sum_univ_succ]

private def form (s : V → ℝ) (k : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, s x * s y * k x y

private def layer (k : V → V → ℝ) (a b : V) : ℝ :=
  ∑ x, ∑ y, mark x a * mark y b * k x y

private lemma exchange (f : V → V → V → V → ℝ) :
    (∑ x, ∑ y, ∑ a, ∑ b, f x y a b) = ∑ a, ∑ b, ∑ x, ∑ y, f x y a b := by
  calc
    _ = ∑ x, ∑ a, ∑ y, ∑ b, f x y a b :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ y, ∑ b, f x y a b := Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ b, ∑ y, f x y a b :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Expand both arguments of the quadratic form in indicators of nested rank prefixes. -/
private lemma expand_form (s : V → ℝ) (k : V → V → ℝ) :
    form s k = ∑ a, ∑ b, (gaps s a * gaps s b) * layer k a b := by
  unfold form
  calc
    _ = ∑ x, ∑ y, ∑ a, ∑ b,
        (gaps s a * gaps s b) * (mark x a * mark y b * k x y) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      conv_lhs => rw [gaps_sum s x]
      conv_lhs => rw [gaps_sum s y]
      rw [Finset.sum_mul, Finset.sum_mul]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ a, ∑ b, ∑ x, ∑ y,
        (gaps s a * gaps s b) * (mark x a * mark y b * k x y) := exchange _
    _ = _ := by simp only [layer, Finset.mul_sum]

private def rankDist (σ : Equiv.Perm V) (x y : V) : ℝ :=
  distN (σ x) (σ y)

private def distinctWeight (x y : V) : ℝ := if x = y then 0 else 1

private lemma layer_dist (σ : Equiv.Perm V) (a b : V) :
    layer (rankDist σ) a b = (costN σ a b : ℝ) := by
  simp only [layer, costN, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : x ≤ a <;> by_cases h' : y ≤ b <;> simp [mark, rankDist, h, h']

private lemma layer_distinct (a b : V) :
    layer distinctWeight a b = (offN a b : ℝ) := by
  simp only [layer, offN, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : x ≤ a <;> by_cases h' : y ≤ b <;> by_cases he : x = y <;>
    simp [mark, distinctWeight, *]

private lemma ranked_actual (p : V → ℝ) (σ : Equiv.Perm V) :
    D p = form (p ∘ σ) (rankDist σ) := by
  symm
  calc
    _ = ∑ x, ∑ y, p (σ x) * p y * (distN (σ x) y : ℝ) :=
      Finset.sum_congr rfl fun x _ => Equiv.sum_comp σ (fun y => p (σ x) * p y * (distN (σ x) y : ℝ))
    _ = D p := Equiv.sum_comp σ (fun x => ∑ y, p x * p y * (distN x y : ℝ))

private lemma form_distinct (q : V → ℝ) :
    form q distinctWeight = (∑ x, q x)^2 - ∑ x, (q x)^2 := by
  classical
  have hr (x : V) :
      (∑ y, q x * q y * distinctWeight x y) = (∑ y, q x * q y) - q x * q x := by
    calc
      _ = ∑ y, (q x * q y - if x = y then q x * q y else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : x = y <;> simp [distinctWeight, h]
      _ = _ := by simp [Finset.sum_sub_distrib]
  unfold form
  simp_rw [hr]
  rw [Finset.sum_sub_distrib, pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum, pow_two]

private lemma ranked_bound (s : V → ℝ) (σ : Equiv.Perm V)
    (hs : Antitone s) (h₀ : ∀ i, 0 ≤ s i) :
    2 * form s (rankDist σ) + 3 * form s (rankDist refOrder) ≤ 9 * form s distinctWeight := by
  simp_rw [expand_form, layer_dist, layer_distinct, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  have h : 2 * (costN σ a b : ℝ) + 3 * (costN refOrder a b : ℝ) ≤ 9 * (offN a b : ℝ) := by
    exact_mod_cast layer_bound σ a b
  have hp := mul_nonneg (gaps_nonneg s hs h₀ a) (gaps_nonneg s hs h₀ b)
  nlinarith only [mul_le_mul_of_nonneg_left h hp]

/-- Sharp denominator-free inequality on the six-vertex adjacent-swap cycle. -/
theorem core_bound (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) :
    2 * D p + 3 * L p ≤ 5 * R p := by
  classical
  let σ := Tuple.sort (fun i => -(p i))
  let s := p ∘ σ
  have hs : Antitone s := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(p i)) hij)
  have h₀ (i : V) : 0 ≤ s i := hp (σ i)
  have hL : L p ≤ form s (rankDist refOrder) := by
    let τ := refOrder.symm.trans σ
    refine (L_le p τ).trans_eq ?_
    rw [ranked_actual (p ∘ τ) refOrder]
    congr 1
    ext i
    simp [τ, s, Function.comp_def]
  have hR : 9 * form s distinctWeight = 5 * R p := by
    rw [form_distinct]
    have hsum : (∑ i, s i) = ∑ i, p i := Equiv.sum_comp σ p
    have hsq : (∑ i, s i ^ 2) = ∑ i, p i ^ 2 := Equiv.sum_comp σ (fun i => p i ^ 2)
    rw [hsum, hsq, R]
    ring
  calc
    _ ≤ 2 * form s (rankDist σ) + 3 * form s (rankDist refOrder) := by
      rw [ranked_actual p σ]
      exact add_le_add (le_refl (2 * form s (rankDist σ)))
        (mul_le_mul_of_nonneg_left hL (by norm_num : 0 ≤ (3 : ℝ)))
    _ ≤ 9 * form s distinctWeight := ranked_bound s σ hs h₀
    _ = _ := hR

end

end WordOrder

-- WordOrder/Mean.lean
/-! The exact mean over all relabelings of the six positions. -/

namespace WordOrder

open scoped BigOperators

private theorem sum_rotate {α β γ A : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [AddCommMonoid A] (f : α → β → γ → A) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem permute_pairs {A : Type*} [AddCommMonoid A]
    (e : Equiv.Perm V) (f : V → V → A) :
    (∑ i, ∑ j, f (e i) (e j)) = ∑ i, ∑ j, f i j := by
  calc
    _ = ∑ i, ∑ j, f (e i) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp e (f (e i))
    _ = _ := Equiv.sum_comp e (fun i => ∑ j, f i j)

/-- Total distance of a fixed ordered pair under all relabelings. -/
private def pairWeight (i j : V) : ℕ :=
  ∑ σ : Equiv.Perm V, distN (σ.symm i) (σ.symm j)

private theorem pairWeight_perm (e : Equiv.Perm V) (i j : V) :
    pairWeight (e i) (e j) = pairWeight i j :=
  Fintype.sum_equiv (Equiv.mulLeft e.symm) _ _ (fun _ => rfl)

private theorem pairWeight_diag (i : V) : pairWeight i i = 0 := by
  simp [pairWeight, distN]

/-- All ordered pairs of distinct positions lie in one orbit. -/
private theorem pairWeight_nondiag {i j : V} (h : i ≠ j) :
    pairWeight i j = pairWeight 0 1 := by
  let s := Equiv.swap (0 : V) i
  have hs : s 0 = i := Equiv.swap_apply_left ..
  have hi : i ≠ s 1 := by
    intro he
    have : (0 : V) = 1 := s.injective (hs.trans he)
    exact (by decide : (0 : V) ≠ 1) this
  let e := s.trans (Equiv.swap (s 1) j)
  have he0 : e 0 = i := by
    change Equiv.swap (s 1) j (s 0) = i
    rw [hs]
    exact Equiv.swap_apply_of_ne_of_ne hi h
  have he1 : e 1 = j := Equiv.swap_apply_left ..
  simpa only [he0, he1] using pairWeight_perm e 0 1

private theorem pairWeight_eq (i j : V) :
    pairWeight i j = if i = j then 0 else 1296 := by
  have equivariant (a b : V) :
      pairWeight a b = if a = b then 0 else pairWeight 0 1 := by
    split_ifs with h
    · subst b
      exact pairWeight_diag a
    · exact pairWeight_nondiag h
  have hdist : (∑ a : V, ∑ b : V, distN a b) = 54 := by decide
  have htotal : (∑ a : V, ∑ b : V, pairWeight a b) = 720 * 54 := by
    unfold pairWeight
    rw [sum_rotate]
    simp_rw [permute_pairs _ distN, hdist]
    simp [Fintype.card_perm, Nat.factorial]
  have hcount : (∑ a : V, ∑ b : V, pairWeight a b) = 30 * pairWeight 0 1 := by
    calc
      _ = ∑ a : V, ∑ b : V, (if a = b then 0 else pairWeight 0 1) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        exact equivariant a b
      _ = _ := by
        simp [Fin.sum_univ_succ]
        omega
  have h01 : pairWeight 0 1 = 1296 := by omega
  rw [equivariant i j, h01]

private theorem D_reindexed (p : V → ℝ) (σ : Equiv.Perm V) :
    D (p ∘ σ) = ∑ i, ∑ j, p i * p j * (distN (σ.symm i) (σ.symm j) : ℝ) := by
  simpa only [D, Function.comp_apply, Equiv.apply_symm_apply] using
    (permute_pairs σ.symm (fun i j => p (σ i) * p (σ j) * (distN i j : ℝ))).symm

/-- Exact uniform mean, with one term per permutation even when some weights coincide. -/
theorem random_mean_eq (p : V → ℝ) :
    (∑ σ : Equiv.Perm V, D (p ∘ σ)) / 720 = R p := by
  have hpair (i j : V) :
      (∑ σ : Equiv.Perm V, p i * p j * (distN (σ.symm i) (σ.symm j) : ℝ)) =
        (p i * p j - (if i = j then p i ^ 2 else 0)) * 1296 := by
    rw [← Finset.mul_sum, ← Nat.cast_sum]
    change p i * p j * (pairWeight i j : ℝ) = _
    rw [pairWeight_eq]
    split_ifs with h
    · subst j
      simp [sq]
    · norm_num
  have h : (∑ σ : Equiv.Perm V, D (p ∘ σ)) =
      ((∑ i, p i) ^ 2 - ∑ i, (p i)^2) * 1296 := by
    simp_rw [D_reindexed]
    rw [← sum_rotate (fun i j (σ : Equiv.Perm V) =>
      p i * p j * (distN (σ.symm i) (σ.symm j) : ℝ))]
    simp_rw [hpair, ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp [sq, Fintype.sum_mul_sum]
  rw [h, R]
  ring

end WordOrder

-- WordOrder/Sharp.lean
/-! Explicit probability vectors attaining the lower bound for each support size
strictly greater than three. The minimum is certified independently of the lower
bound on the optimality index. -/

namespace WordOrder

open scoped BigOperators

namespace Sharp

/-- Each example has four equal large weights and two distinguished positions.
    The second distinguished position may also carry zero weight. -/
private def raw (t : Fin 3) (a b i : V) : ℕ :=
  if i = a then (if t = 2 then 1 else 0)
  else if i = b then t.val else t.val + 1

private def mass (t : Fin 3) : ℕ := if t = 0 then 4 else if t = 1 then 9 else 15
private def squares (t : Fin 3) : ℕ := if t = 0 then 4 else if t = 1 then 17 else 41
private def observed (t : Fin 3) : ℕ := if t = 0 then 24 else if t = 1 then 120 else 336
private def minimum (t : Fin 3) : ℕ := if t = 0 then 20 else if t = 1 then 112 else 328

private def natEnergy (w : V → ℕ) : ℕ :=
  ∑ i, ∑ j, w i * w j * distN i j

/-- Entries in cycle order are (0,1,1,0,1,1)/4, (0,2,2,1,2,2)/9
and (1,3,3,2,3,3)/15 respectively. -/
noncomputable def probability (t : Fin 3) (i : V) : ℝ := (raw t 0 3 i : ℝ) / mass t

/- Only the locations of the two distinguished weights affect the energy.
    Checking all ordered pairs of distinct locations covers every permutation. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem integer_table : ∀ t : Fin 3,
    0 < mass t ∧
    (∑ i, raw t 0 3 i) = mass t ∧
    (∑ i, (raw t 0 3 i)^2) = squares t ∧
    ((Finset.univ : Finset V).filter (fun i => 0 < raw t 0 3 i)).card = 4 + t.val ∧
    natEnergy (raw t 0 3) = observed t ∧
    natEnergy (raw t 0 1) = minimum t ∧
    ∀ a b : V, a ≠ b → minimum t ≤ natEnergy (raw t a b) := by
  decide

private theorem sum_scaled (s : Finset V) (f : V → ℝ) (z : ℝ) :
    (∑ i ∈ s, f i) / z = ∑ i ∈ s, f i / z := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem normalized_energy (w : V → ℕ) (z : ℝ) :
    D (fun i => (w i : ℝ) / z) = (natEnergy w : ℝ) / z^2 := by
  unfold D natEnergy
  push_cast
  simp only [sum_scaled]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

private theorem moved (t : Fin 3) (σ : Equiv.Perm V) :
    probability t ∘ σ =
      fun i => (raw t (σ.symm 0) (σ.symm 3) i : ℝ) / mass t := by
  funext i
  have h (j : V) : σ i = j ↔ i = σ.symm j := by
    simpa only [σ.apply_symm_apply] using
      (σ.injective.eq_iff : σ i = σ (σ.symm j) ↔ i = σ.symm j)
  simp only [Function.comp_apply, probability, raw, h]

private theorem minimum_energy (t : Fin 3) : L (probability t) =
    (minimum t : ℝ) / (mass t : ℝ)^2 := by
  obtain ⟨_, _, _, _, _, hadj, hlow⟩ := integer_table t
  apply le_antisymm
  · let σ := Equiv.swap (1 : V) 3
    have h₀ : σ.symm 0 = 0 := by decide
    have h₃ : σ.symm 3 = 1 := by decide
    simpa only [moved, normalized_energy, h₀, h₃, hadj] using L_le (probability t) σ
  · apply le_L
    intro σ
    rw [moved, normalized_energy]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast hlow (σ.symm 0) (σ.symm 3) (σ.symm.injective.ne (by decide))

/-- Each of the three displayed vectors is a normalized probability, has the
stated support, has a nonzero denominator, and attains the lower bound. -/
theorem sharp_examples (t : Fin 3) :
    (∀ i, 0 ≤ probability t i) ∧ (∑ i, probability t i) = 1 ∧
    ((Finset.univ : Finset V).filter (fun i => 0 < probability t i)).card = 4 + t.val ∧
    L (probability t) < R (probability t) ∧ omega (probability t) = -(3/2 : ℝ) := by
  obtain ⟨hpos, hm, hsq, hc, hD, _, _⟩ := integer_table t
  have hz : (0 : ℝ) < mass t := by exact_mod_cast hpos
  have hm' : (∑ i, (raw t 0 3 i : ℝ)) = mass t := by exact_mod_cast hm
  have hsq' : (∑ i, (raw t 0 3 i : ℝ)^2) = squares t := by exact_mod_cast hsq
  have htotal : (∑ i, probability t i) = 1 := by
    simp only [probability, ← sum_scaled, hm', div_self hz.ne']
  have hsquare : (∑ i, (probability t i)^2) = (squares t : ℝ)/(mass t : ℝ)^2 := by
    simp only [probability, div_pow, ← sum_scaled, hsq']
  have hactual : D (probability t) = (observed t : ℝ)/(mass t : ℝ)^2 := by
    change D (fun i => (raw t 0 3 i : ℝ) / (mass t : ℝ)) = _
    rw [normalized_energy, hD]
  have href : R (probability t) = (9/5 : ℝ) * (1 - (squares t : ℝ)/(mass t : ℝ)^2) := by
    simp only [R, htotal, one_pow, hsquare]
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) hz.le, htotal, ?_, ?_⟩
  · simpa only [probability, div_pos_iff_of_pos_right hz, Nat.cast_pos] using hc
  · rw [omega, minimum_energy, href, hactual]
    fin_cases t <;> norm_num [mass, squares, observed, minimum]

end Sharp
end WordOrder

-- WordOrder.lean
/-! Answer to the question posed in Appendix B.3 of arXiv:2604.01938v7. -/
namespace WordOrder

open scoped BigOperators

set_option maxRecDepth 4096
attribute [local irreducible] D L R

/-- A stronger statement that only needs nonnegative weights and a positive denominator. -/
theorem omega_lower_bound (p : V → ℝ) (h : ∀ i, 0 ≤ p i) (hden : L p < R p) :
    -(3/2 : ℝ) ≤ omega p := by
  unfold omega
  apply (le_div_iff₀ (sub_pos.mpr hden)).2
  linarith only [core_bound p h]

/-- No normalized three-constituent distribution of support greater than three,
with defined index, violates the proposed bound. -/
theorem no_counterexample :
    ¬ ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      3 < ((Finset.univ : Finset V).filter (fun i => 0 < p i)).card ∧
      L p < R p ∧ omega p < -(3/2 : ℝ) := by
  rintro ⟨p, hp, _, _, hden, hlt⟩
  exact (not_lt_of_ge (omega_lower_bound p hp hden)) hlt

/-- The minimum is attained separately on each of the three support classes. -/
theorem sharp_minimum (m : ℕ) (hm₄ : 4 ≤ m) (hm₆ : m ≤ 6) :
    IsLeast {x : ℝ | ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
        ((Finset.univ : Finset V).filter (fun i => 0 < p i)).card = m ∧
        L p < R p ∧ omega p = x} (-(3/2 : ℝ)) := by
  let t : Fin 3 := ⟨m - 4, by omega⟩
  obtain ⟨hn, hsum, hs, hd, he⟩ := Sharp.sharp_examples t
  have hcard : 4 + t.val = m := by change 4 + (m - 4) = m; omega
  constructor
  · exact ⟨Sharp.probability t, hn, hsum, hs.trans hcard, hd, he⟩
  · rintro x ⟨p, hp, _, _, hden, rfl⟩
    exact omega_lower_bound p hp hden

end WordOrder
/-! ## Equality and zero denominators on the six-cycle
All indices are zero-based. The paper's layer i is represented by i - 1.
The ranked predicates describe the placement as well as the values of the weights. -/
namespace WordOrder

open scoped BigOperators
open Finset

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

-- First strengthen the original upper bound on L to an exact formula.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefix_min_table :
    ∀ s t : Finset V, (s ⊆ t ∨ t ⊆ s) → 0 < s.card → 0 < t.card →
      costN refOrder (endRank s.card) (endRank t.card) ≤ pairCost s t := by
  decide +kernel

private theorem prefix_card_positive (σ : Equiv.Perm V) (a : V) :
    0 < (prefixPositions σ a).card := by
  simp only [prefixPositions, Finset.card_map]
  exact (by decide : ∀ a : V, 0 < (rankPrefix a).card) a

/-- The reference ordering simultaneously minimizes every nested prefix cost. -/
theorem layer_min (σ : Equiv.Perm V) (a b : V) :
    costN refOrder a b ≤ costN σ a b := by
  have h := prefix_min_table _ _ (comparable σ a b)
    (prefix_card_positive σ a) (prefix_card_positive σ b)
  simpa only [positions_cost, rank_of_size] using h

private lemma ref_form_le (s : V → ℝ) (σ : Equiv.Perm V)
    (hs : Antitone s) (h₀ : ∀ i, 0 ≤ s i) :
    form s (rankDist refOrder) ≤ form s (rankDist σ) := by
  simp_rw [expand_form, layer_dist]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  have h : (costN refOrder a b : ℝ) ≤ (costN σ a b : ℝ) := by
    exact_mod_cast layer_min σ a b
  exact mul_le_mul_of_nonneg_left h
    (mul_nonneg (gaps_nonneg s hs h₀ a) (gaps_nonneg s hs h₀ b))

private theorem L_eq_ref_form (p : V → ℝ) (σ : Equiv.Perm V)
    (hp : ∀ i, 0 ≤ p i) (hs : Antitone (p ∘ σ)) :
    L p = form (p ∘ σ) (rankDist refOrder) := by
  classical
  apply le_antisymm
  · let τ := refOrder.symm.trans σ
    refine (L_le p τ).trans_eq ?_
    rw [ranked_actual (p ∘ τ) refOrder]
    congr 1
    ext i
    simp [τ, Function.comp_def]
  · apply le_L
    intro τ
    let ρ := σ.trans τ.symm
    have hr : (p ∘ τ) ∘ ρ = p ∘ σ := by
      ext i
      simp [ρ, Function.comp_def]
    rw [ranked_actual (p ∘ τ) ρ, hr]
    exact ref_form_le (p ∘ σ) ρ hs (fun i => hp (σ i))

/-- Assign the descending weights to the fixed reference positions. -/
theorem reference_minimizes (p : V → ℝ) (σ : Equiv.Perm V)
    (hp : ∀ i, 0 ≤ p i) (hs : Antitone (p ∘ σ)) :
    L p = D (p ∘ (refOrder.symm.trans σ)) := by
  rw [L_eq_ref_form p σ hp hs, ranked_actual (p ∘ (refOrder.symm.trans σ)) refOrder]
  congr 1
  ext i
  simp [Function.comp_def]

private lemma ranked_R (p : V → ℝ) (σ : Equiv.Perm V) :
    9 * form (p ∘ σ) distinctWeight = 5 * R p := by
  rw [form_distinct]
  have hsum : (∑ i, (p ∘ σ) i) = ∑ i, p i := Equiv.sum_comp σ p
  have hsq : (∑ i, ((p ∘ σ) i)^2) = ∑ i, (p i)^2 :=
    Equiv.sum_comp σ (fun i => p i ^ 2)
  rw [hsum, hsq, R]
  ring

private def equalitySlack (σ : Equiv.Perm V) (a b : V) : ℝ :=
  9 * (offN a b : ℝ) - 2 * (costN σ a b : ℝ) - 3 * (costN refOrder a b : ℝ)

private def denominatorSlack (a b : V) : ℝ :=
  9 * (offN a b : ℝ) - 5 * (costN refOrder a b : ℝ)

private lemma equalitySlack_nonneg (σ : Equiv.Perm V) (a b : V) :
    0 ≤ equalitySlack σ a b := by
  have h : 2 * (costN σ a b : ℝ) + 3 * (costN refOrder a b : ℝ) ≤
      9 * (offN a b : ℝ) := by exact_mod_cast layer_bound σ a b
  unfold equalitySlack
  linarith only [h]

private theorem denominator_table : ∀ a b : V,
    5 * costN refOrder a b ≤ 9 * offN a b := by decide +kernel

private lemma denominatorSlack_nonneg (a b : V) : 0 ≤ denominatorSlack a b := by
  have h : 5 * (costN refOrder a b : ℝ) ≤ 9 * (offN a b : ℝ) := by
    exact_mod_cast denominator_table a b
  exact sub_nonneg.mpr h

private lemma equality_identity (p : V → ℝ) (σ : Equiv.Perm V)
    (hp : ∀ i, 0 ≤ p i) (hs : Antitone (p ∘ σ)) :
    5 * R p - (2 * D p + 3 * L p) =
      ∑ a, ∑ b, (gaps (p ∘ σ) a * gaps (p ∘ σ) b) * equalitySlack σ a b := by
  rw [← ranked_R p σ, ranked_actual p σ, L_eq_ref_form p σ hp hs]
  simp_rw [expand_form, layer_dist, layer_distinct, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  unfold equalitySlack
  ring

private lemma denominator_identity (p : V → ℝ) (σ : Equiv.Perm V)
    (hp : ∀ i, 0 ≤ p i) (hs : Antitone (p ∘ σ)) :
    5 * (R p - L p) =
      ∑ a, ∑ b, (gaps (p ∘ σ) a * gaps (p ∘ σ) b) * denominatorSlack a b := by
  rw [mul_sub, ← ranked_R p σ, L_eq_ref_form p σ hp hs]
  simp_rw [expand_form, layer_dist, layer_distinct, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  unfold denominatorSlack
  ring

-- Nonnegative real coefficients; no appeal to finite sampling of real weights.
private lemma weighted_zero_iff (t : V → ℝ) (k : V → V → ℝ)
    (ht : ∀ a, 0 ≤ t a) (hk : ∀ a b, 0 ≤ k a b) :
    (∑ a, ∑ b, (t a * t b) * k a b) = 0 ↔
      ∀ a b, 0 < t a → 0 < t b → k a b = 0 := by
  classical
  have hn (a b : V) : 0 ≤ (t a * t b) * k a b :=
    mul_nonneg (mul_nonneg (ht a) (ht b)) (hk a b)
  constructor
  · intro h a b ha hb
    have h₁ : (t a * t b) * k a b ≤ ∑ j, (t a * t j) * k a j :=
      Finset.single_le_sum (fun j _ => hn a j) (Finset.mem_univ b)
    have h₂ : (∑ j, (t a * t j) * k a j) ≤ ∑ i, ∑ j, (t i * t j) * k i j :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hn i j))
        (Finset.mem_univ a)
    have hz : (t a * t b) * k a b = 0 := by
      have hle := h₁.trans h₂
      rw [h] at hle
      exact le_antisymm hle (hn a b)
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (mul_pos ha hb))
  · intro h
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases ha : 0 < t a
    · by_cases hb : 0 < t b
      · rw [h a b ha hb, mul_zero]
      · have hz : t b = 0 := le_antisymm (le_of_not_gt hb) (ht b)
        simp [hz]
    · have hz : t a = 0 := le_antisymm (le_of_not_gt ha) (ht a)
      simp [hz]

private abbrev highAllowed (a : V) : Prop := a = 0 ∨ a = 1 ∨ a = 5
private abbrev lowAllowed (a : V) : Prop := a = 3 ∨ a = 4 ∨ a = 5
private abbrev degHighAllowed (a : V) : Prop := a = 0 ∨ a = 5
private abbrev degLowAllowed (a : V) : Prop := a = 4 ∨ a = 5
private abbrev together (P Q : V → Prop) (a b : V) : Prop :=
  (P a ∧ P b) ∨ (Q a ∧ Q b)

-- The last layer is a constant and is compatible with *every* single layer.
-- Diagonal coefficients are indispensable for inferring the support.
private abbrev rawEqualityPair (a b : V) : Prop :=
  a = 5 ∨ b = 5 ∨ together highAllowed lowAllowed a b
private abbrev rawDenominatorPair (a b : V) : Prop :=
  a = 5 ∨ b = 5 ∨ together degHighAllowed degLowAllowed a b

private theorem equality_pair_diags : ∀ a b : V,
    rawEqualityPair a b → rawEqualityPair a a → rawEqualityPair b b →
      together highAllowed lowAllowed a b := by decide +kernel
private theorem denominator_pair_diags : ∀ a b : V,
    rawDenominatorPair a b → rawDenominatorPair a a → rawDenominatorPair b b →
      together degHighAllowed degLowAllowed a b := by decide +kernel

private lemma support_choice (t : V → ℝ) (P Q : V → Prop) :
    (∀ a b, 0 < t a → 0 < t b → together P Q a b) ↔
      (∀ a, 0 < t a → P a) ∨ (∀ a, 0 < t a → Q a) := by
  classical
  constructor
  · intro h
    by_cases hh : ∀ a, 0 < t a → P a
    · exact Or.inl hh
    · have hex : ∃ a, 0 < t a ∧ ¬ P a := by
        by_contra hn
        apply hh
        intro a ha
        by_contra hna
        exact hn ⟨a, ha, hna⟩
      obtain ⟨a, ha, hna⟩ := hex
      right
      intro b hb
      rcases h a b ha hb with hab | hab
      · exact False.elim (hna hab.1)
      · exact hab.2
  · rintro (h | h) a b ha hb
    · exact Or.inl ⟨h a ha, h b hb⟩
    · exact Or.inr ⟨h a ha, h b hb⟩

-- Finite certificate on subsets, avoiding a 720-permutation × 36-pair
-- real-weight check. The two diagonal tests encode the antipodal geometry.
private abbrev equalityCriterion (a b : V) (ca cb : ℕ) : Prop :=
  rawEqualityPair a b ∧
  (a = 1 ∧ b ≠ 5 → ca = 6) ∧
  (b = 1 ∧ a ≠ 5 → cb = 6) ∧
  (a = 3 ∧ b ≠ 5 → ca = 24) ∧
  (b = 3 ∧ a ≠ 5 → cb = 24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_equality_certificate :
    ∀ s t : Finset V, (s ⊆ t ∨ t ⊆ s) → 0 < s.card → 0 < t.card →
      (2 * pairCost s t + 3 * costN refOrder (endRank s.card) (endRank t.card) =
          9 * offN (endRank s.card) (endRank t.card) ↔
        equalityCriterion (endRank s.card) (endRank t.card) (pairCost s s) (pairCost t t)) := by
  decide +kernel

private theorem layer_equality_certificate (σ : Equiv.Perm V) (a b : V) :
    2 * costN σ a b + 3 * costN refOrder a b = 9 * offN a b ↔
      equalityCriterion a b (costN σ a a) (costN σ b b) := by
  have h := finite_equality_certificate _ _ (comparable σ a b)
    (prefix_card_positive σ a) (prefix_card_positive σ b)
  simpa only [positions_cost, rank_of_size] using h

private lemma slack_zero_iff (σ : Equiv.Perm V) (a b : V) :
    equalitySlack σ a b = 0 ↔
      equalityCriterion a b (costN σ a a) (costN σ b b) := by
  unfold equalitySlack
  constructor
  · intro h
    apply (layer_equality_certificate σ a b).mp
    have hr : 2 * (costN σ a b : ℝ) + 3 * (costN refOrder a b : ℝ) =
        9 * (offN a b : ℝ) := by linarith only [h]
    exact_mod_cast hr
  · intro h
    have hn := (layer_equality_certificate σ a b).mpr h
    have hr : 2 * (costN σ a b : ℝ) + 3 * (costN refOrder a b : ℝ) =
        9 * (offN a b : ℝ) := by exact_mod_cast hn
    linarith only [hr]

private theorem denominator_equality_table : ∀ a b : V,
    5 * costN refOrder a b = 9 * offN a b ↔ rawDenominatorPair a b := by
  decide +kernel

private lemma denominator_zero_iff (a b : V) :
    denominatorSlack a b = 0 ↔ rawDenominatorPair a b := by
  unfold denominatorSlack
  constructor
  · intro h
    apply (denominator_equality_table a b).mp
    have hr : 5 * (costN refOrder a b : ℝ) = 9 * (offN a b : ℝ) := by
      linarith only [h]
    exact_mod_cast hr
  · intro h
    have hn := (denominator_equality_table a b).mpr h
    have hr : 5 * (costN refOrder a b : ℝ) = 9 * (offN a b : ℝ) := by
      exact_mod_cast hn
    linarith only [hr]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem diagonal_antipodal : ∀ σ : Equiv.Perm V,
    (costN σ 1 1 = 6 ↔ distN (σ 0) (σ 1) = 3) ∧
    (costN σ 3 3 = 24 ↔ distN (σ 4) (σ 5) = 3) := by
  decide +kernel

/-- Degenerate sorted assignments: all but at most one weight are equal. -/
def rankDegenerate (s : V → ℝ) : Prop :=
  (∀ a, 0 < gaps s a → degHighAllowed a) ∨
  (∀ a, 0 < gaps s a → degLowAllowed a)

/-- Equality in the denominator-free bound, including zero denominators. -/
def rankCoreExtremal (s : V → ℝ) (σ : Equiv.Perm V) : Prop :=
  ((∀ a, 0 < gaps s a → highAllowed a) ∧
    (0 < gaps s 1 → distN (σ 0) (σ 1) = 3)) ∨
  ((∀ a, 0 < gaps s a → lowAllowed a) ∧
    (0 < gaps s 3 → distN (σ 4) (σ 5) = 3))

/-- Exactly the two nondegenerate extremal patterns, in ranked coordinates. -/
def rankDefinedExtremal (s : V → ℝ) (σ : Equiv.Perm V) : Prop :=
  ((∀ a, 0 < gaps s a → highAllowed a) ∧ 0 < gaps s 1 ∧ distN (σ 0) (σ 1) = 3) ∨
  ((∀ a, 0 < gaps s a → lowAllowed a) ∧ 0 < gaps s 3 ∧ distN (σ 4) (σ 5) = 3)

private lemma active_equality_iff (s : V → ℝ) (σ : Equiv.Perm V) :
    (∀ a b, 0 < gaps s a → 0 < gaps s b → equalitySlack σ a b = 0) ↔
      rankCoreExtremal s σ := by
  constructor
  · intro h
    have hr (a b : V) (ha : 0 < gaps s a) (hb : 0 < gaps s b) :
        rawEqualityPair a b := ((slack_zero_iff σ a b).mp (h a b ha hb)).1
    have hp (a b : V) (ha : 0 < gaps s a) (hb : 0 < gaps s b) :
        together highAllowed lowAllowed a b :=
      equality_pair_diags a b (hr a b ha hb) (hr a a ha ha) (hr b b hb hb)
    have ht (ha : 0 < gaps s 1) : distN (σ 0) (σ 1) = 3 := by
      have hc := ((slack_zero_iff σ 1 1).mp (h 1 1 ha ha)).2.1
        ⟨rfl, by decide⟩
      exact (diagonal_antipodal σ).1.mp hc
    have hl (ha : 0 < gaps s 3) : distN (σ 4) (σ 5) = 3 := by
      have hc := ((slack_zero_iff σ 3 3).mp (h 3 3 ha ha)).2.2.2.1
        ⟨rfl, by decide⟩
      exact (diagonal_antipodal σ).2.mp hc
    rcases (support_choice (gaps s) highAllowed lowAllowed).mp hp with hh | hh
    · exact Or.inl ⟨hh, ht⟩
    · exact Or.inr ⟨hh, hl⟩
  · intro h a b ha hb
    have hab : together highAllowed lowAllowed a b := by
      rcases h with ⟨hh, _⟩ | ⟨hl, _⟩
      · exact Or.inl ⟨hh a ha, hh b hb⟩
      · exact Or.inr ⟨hl a ha, hl b hb⟩
    have ht (hpos : 0 < gaps s 1) : costN σ 1 1 = 6 := by
      rcases h with ⟨_, ht⟩ | ⟨hl, _⟩
      · exact (diagonal_antipodal σ).1.mpr (ht hpos)
      · exact False.elim ((by decide : ¬ lowAllowed 1) (hl 1 hpos))
    have hl (hpos : 0 < gaps s 3) : costN σ 3 3 = 24 := by
      rcases h with ⟨hh, _⟩ | ⟨_, hl⟩
      · exact False.elim ((by decide : ¬ highAllowed 3) (hh 3 hpos))
      · exact (diagonal_antipodal σ).2.mpr (hl hpos)
    apply (slack_zero_iff σ a b).mpr
    refine ⟨Or.inr (Or.inr hab), ?_, ?_, ?_, ?_⟩
    · rintro ⟨rfl, _⟩; exact ht ha
    · rintro ⟨rfl, _⟩; exact ht hb
    · rintro ⟨rfl, _⟩; exact hl ha
    · rintro ⟨rfl, _⟩; exact hl hb

private lemma active_denominator_iff (s : V → ℝ) :
    (∀ a b, 0 < gaps s a → 0 < gaps s b → denominatorSlack a b = 0) ↔
      rankDegenerate s := by
  constructor
  · intro h
    have hr (a b : V) (ha : 0 < gaps s a) (hb : 0 < gaps s b) :
        rawDenominatorPair a b := (denominator_zero_iff a b).mp (h a b ha hb)
    apply (support_choice (gaps s) degHighAllowed degLowAllowed).mp
    intro a b ha hb
    exact denominator_pair_diags a b (hr a b ha hb) (hr a a ha ha) (hr b b hb hb)
  · intro h a b ha hb
    apply (denominator_zero_iff a b).mpr
    exact Or.inr (Or.inr ((support_choice (gaps s) degHighAllowed degLowAllowed).mpr h a b ha hb))

/-- Full equality classification of the denominator-free inequality. -/
theorem ranked_core_equality_iff (p : V → ℝ) (σ : Equiv.Perm V)
    (hp : ∀ i, 0 ≤ p i) (hs : Antitone (p ∘ σ)) :
    2 * D p + 3 * L p = 5 * R p ↔ rankCoreExtremal (p ∘ σ) σ := by
  have h₀ (i : V) : 0 ≤ (p ∘ σ) i := hp (σ i)
  have he : 2 * D p + 3 * L p = 5 * R p ↔
      5 * R p - (2 * D p + 3 * L p) = 0 := by
    constructor <;> intro h <;> linarith only [h]
  rw [he, equality_identity p σ hp hs]
  exact (weighted_zero_iff (gaps (p ∘ σ)) (equalitySlack σ)
    (gaps_nonneg _ hs h₀) (equalitySlack_nonneg σ)).trans (active_equality_iff _ σ)

/-- Exact characterization of zero denominator, without assuming normalization. -/
theorem ranked_denominator_zero_iff (p : V → ℝ) (σ : Equiv.Perm V)
    (hp : ∀ i, 0 ≤ p i) (hs : Antitone (p ∘ σ)) :
    R p = L p ↔ rankDegenerate (p ∘ σ) := by
  have h₀ (i : V) : 0 ≤ (p ∘ σ) i := hp (σ i)
  have hfive : R p = L p ↔ 5 * (R p - L p) = 0 := by
    constructor <;> intro h <;> linarith only [h]
  rw [hfive, denominator_identity p σ hp hs]
  exact (weighted_zero_iff (gaps (p ∘ σ)) denominatorSlack
    (gaps_nonneg _ hs h₀) denominatorSlack_nonneg).trans (active_denominator_iff _)

private lemma ranked_L_le_R (p : V → ℝ) (σ : Equiv.Perm V)
    (hp : ∀ i, 0 ≤ p i) (hs : Antitone (p ∘ σ)) : L p ≤ R p := by
  have h₀ (i : V) : 0 ≤ (p ∘ σ) i := hp (σ i)
  have h : 0 ≤ 5 * (R p - L p) := by
    rw [denominator_identity p σ hp hs]
    exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
      mul_nonneg (mul_nonneg (gaps_nonneg _ hs h₀ a) (gaps_nonneg _ hs h₀ b))
        (denominatorSlack_nonneg a b)))
  linarith only [h]

private theorem high_without_two : ∀ a : V, highAllowed a → a ≠ 1 → degHighAllowed a := by decide
private theorem low_without_four : ∀ a : V, lowAllowed a → a ≠ 3 → degLowAllowed a := by decide

private lemma defined_pattern_iff (s : V → ℝ) (σ : Equiv.Perm V) :
    (¬ rankDegenerate s ∧ rankCoreExtremal s σ) ↔ rankDefinedExtremal s σ := by
  constructor
  · rintro ⟨hn, hc⟩
    rcases hc with ⟨hh, ht⟩ | ⟨hl, hb⟩
    · have hpos : 0 < gaps s 1 := by
        by_contra hneg
        apply hn
        left
        intro a ha
        apply high_without_two a (hh a ha)
        intro he
        subst a
        exact hneg ha
      exact Or.inl ⟨hh, hpos, ht hpos⟩
    · have hpos : 0 < gaps s 3 := by
        by_contra hneg
        apply hn
        right
        intro a ha
        apply low_without_four a (hl a ha)
        intro he
        subst a
        exact hneg ha
      exact Or.inr ⟨hl, hpos, hb hpos⟩
  · intro h
    rcases h with ⟨hh, ht, hd⟩ | ⟨hl, hb, hd⟩
    · refine ⟨?_, Or.inl ⟨hh, fun _ => hd⟩⟩
      rintro (h | h)
      · exact (by decide : ¬ degHighAllowed 1) (h 1 ht)
      · exact (by decide : ¬ degLowAllowed 1) (h 1 ht)
    · refine ⟨?_, Or.inr ⟨hl, fun _ => hd⟩⟩
      rintro (h | h)
      · exact (by decide : ¬ degHighAllowed 3) (h 3 hb)
      · exact (by decide : ¬ degLowAllowed 3) (h 3 hb)

private theorem defined_quotient_equality (d l r : ℝ) (hlr : l ≤ r) :
    (l < r ∧ (r - d) / (r - l) = -(3 / 2 : ℝ)) ↔
      (¬ r = l ∧ 2 * d + 3 * l = 5 * r) := by
  have hquotient (h : l < r) :
      (r - d) / (r - l) = -(3 / 2 : ℝ) ↔ 2 * d + 3 * l = 5 * r := by
    rw [div_eq_iff (sub_ne_zero.mpr h.ne.symm)]
    constructor <;> intro he <;> linarith only [he]
  constructor
  · rintro ⟨h, he⟩
    exact ⟨h.ne.symm, (hquotient h).mp he⟩
  · rintro ⟨hn, he⟩
    have h := lt_of_le_of_ne hlr (Ne.symm hn)
    exact ⟨h, (hquotient h).mpr he⟩

section

attribute [local irreducible] D L R

/-- Full classification with the nonzero-denominator condition explicit. -/
theorem ranked_omega_equality_iff (p : V → ℝ) (σ : Equiv.Perm V)
    (hp : ∀ i, 0 ≤ p i) (hs : Antitone (p ∘ σ)) :
    (L p < R p ∧ omega p = -(3/2 : ℝ)) ↔ rankDefinedExtremal (p ∘ σ) σ := by
  unfold omega
  rw [defined_quotient_equality (D p) (L p) (R p) (ranked_L_le_R p σ hp hs),
    ranked_denominator_zero_iff p σ hp hs, ranked_core_equality_iff p σ hp hs]
  exact defined_pattern_iff (p ∘ σ) σ

end

-- Express the gap criterion directly in terms of the sorted weight values.
private lemma gap_zero_of_excluded (s : V → ℝ) (hs : Antitone s)
    (h₀ : ∀ i, 0 ≤ s i) (P : V → Prop) (a : V)
    (h : ∀ i, 0 < gaps s i → P i) (hn : ¬ P a) : gaps s a = 0 :=
  le_antisymm (le_of_not_gt (fun ha => hn (h a ha))) (gaps_nonneg s hs h₀ a)

private lemma high_values_iff (s : V → ℝ) (hs : Antitone s) (h₀ : ∀ i, 0 ≤ s i) :
    (∀ a, 0 < gaps s a → highAllowed a) ↔ s 2 = s 3 ∧ s 3 = s 4 ∧ s 4 = s 5 := by
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (show s 2 - s 3 = 0 from
        gap_zero_of_excluded s hs h₀ highAllowed 2 h (by decide)),
      sub_eq_zero.mp (show s 3 - s 4 = 0 from
        gap_zero_of_excluded s hs h₀ highAllowed 3 h (by decide)),
      sub_eq_zero.mp (show s 4 - s 5 = 0 from
        gap_zero_of_excluded s hs h₀ highAllowed 4 h (by decide))⟩
  · rintro ⟨h23, h34, h45⟩ a ha
    fin_cases a <;> simp_all [gaps, highAllowed]

private lemma low_values_iff (s : V → ℝ) (hs : Antitone s) (h₀ : ∀ i, 0 ≤ s i) :
    (∀ a, 0 < gaps s a → lowAllowed a) ↔ s 0 = s 1 ∧ s 1 = s 2 ∧ s 2 = s 3 := by
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (show s 0 - s 1 = 0 from
        gap_zero_of_excluded s hs h₀ lowAllowed 0 h (by decide)),
      sub_eq_zero.mp (show s 1 - s 2 = 0 from
        gap_zero_of_excluded s hs h₀ lowAllowed 1 h (by decide)),
      sub_eq_zero.mp (show s 2 - s 3 = 0 from
        gap_zero_of_excluded s hs h₀ lowAllowed 2 h (by decide))⟩
  · rintro ⟨h01, h12, h23⟩ a ha
    fin_cases a <;> simp_all [gaps, lowAllowed]

/-- Geometric classification: in decreasing order, four equal smaller
    weights and two antipodal larger ones, or the complementary pattern.
    Antitone s is required separately in the theorem below. -/
def rankValueExtremal (s : V → ℝ) (σ : Equiv.Perm V) : Prop :=
  (s 2 = s 3 ∧ s 3 = s 4 ∧ s 4 = s 5 ∧ s 2 < s 1 ∧ distN (σ 0) (σ 1) = 3) ∨
  (s 0 = s 1 ∧ s 1 = s 2 ∧ s 2 = s 3 ∧ s 4 < s 3 ∧ distN (σ 4) (σ 5) = 3)

private lemma rank_value_iff (s : V → ℝ) (σ : Equiv.Perm V)
    (hs : Antitone s) (h₀ : ∀ i, 0 ≤ s i) :
    rankDefinedExtremal s σ ↔ rankValueExtremal s σ := by
  unfold rankDefinedExtremal rankValueExtremal
  rw [high_values_iff s hs h₀, low_values_iff s hs h₀]
  have h₂ : (0 < gaps s 1) ↔ s 2 < s 1 := by
    change (0 < s 1 - s 2) ↔ s 2 < s 1
    exact sub_pos
  have h₄ : (0 < gaps s 3) ↔ s 4 < s 3 := by
    change (0 < s 3 - s 4) ↔ s 4 < s 3
    exact sub_pos
  rw [h₂, h₄]
  constructor
  · rintro (⟨⟨h1,h2,h3⟩,h4,h5⟩ | ⟨⟨h1,h2,h3⟩,h4,h5⟩)
    · exact Or.inl ⟨h1,h2,h3,h4,h5⟩
    · exact Or.inr ⟨h1,h2,h3,h4,h5⟩
  · rintro (⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩)
    · exact Or.inl ⟨⟨h1,h2,h3⟩,h4,h5⟩
    · exact Or.inr ⟨⟨h1,h2,h3⟩,h4,h5⟩

/-- Complete equality classification for arbitrary nonnegative weights.
    The existence of a descending rank permutation is not an extra assumption. -/
theorem omega_equality_iff (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (L p < R p ∧ omega p = -(3/2 : ℝ)) ↔
      ∃ σ : Equiv.Perm V, Antitone (p ∘ σ) ∧ rankValueExtremal (p ∘ σ) σ := by
  classical
  constructor
  · intro h
    let σ := Tuple.sort (fun i => -(p i))
    have hs : Antitone (p ∘ σ) := by
      intro i j hij
      exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(p i)) hij)
    exact ⟨σ, hs, (rank_value_iff _ σ hs (fun i => hp (σ i))).mp
      ((ranked_omega_equality_iff p σ hp hs).mp h)⟩
  · rintro ⟨σ, hs, h⟩
    exact (ranked_omega_equality_iff p σ hp hs).mpr
      ((rank_value_iff _ σ hs (fun i => hp (σ i))).mpr h)

/-- An unsorted statement of the exact degeneracy criterion in rank coordinates. -/
theorem R_eq_L_iff (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) :
    R p = L p ↔ ∃ σ : Equiv.Perm V, Antitone (p ∘ σ) ∧ rankDegenerate (p ∘ σ) := by
  classical
  constructor
  · intro h
    let σ := Tuple.sort (fun i => -(p i))
    have hs : Antitone (p ∘ σ) := by
      intro i j hij
      exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(p i)) hij)
    exact ⟨σ, hs, (ranked_denominator_zero_iff p σ hp hs).mp h⟩
  · rintro ⟨σ, hs, h⟩
    exact (ranked_denominator_zero_iff p σ hp hs).mpr h

/-- At least five of the sorted weights coincide, including all six equal. -/
def rankFiveEqual (s : V → ℝ) : Prop :=
  (s 1 = s 2 ∧ s 2 = s 3 ∧ s 3 = s 4 ∧ s 4 = s 5) ∨
  (s 0 = s 1 ∧ s 1 = s 2 ∧ s 2 = s 3 ∧ s 3 = s 4)

private lemma degenerate_values_iff (s : V → ℝ) (hs : Antitone s)
    (h₀ : ∀ i, 0 ≤ s i) : rankDegenerate s ↔ rankFiveEqual s := by
  constructor
  · rintro (h | h)
    · left
      exact ⟨sub_eq_zero.mp (show s 1 - s 2 = 0 from
          gap_zero_of_excluded s hs h₀ degHighAllowed 1 h (by decide)),
        sub_eq_zero.mp (show s 2 - s 3 = 0 from
          gap_zero_of_excluded s hs h₀ degHighAllowed 2 h (by decide)),
        sub_eq_zero.mp (show s 3 - s 4 = 0 from
          gap_zero_of_excluded s hs h₀ degHighAllowed 3 h (by decide)),
        sub_eq_zero.mp (show s 4 - s 5 = 0 from
          gap_zero_of_excluded s hs h₀ degHighAllowed 4 h (by decide))⟩
    · right
      exact ⟨sub_eq_zero.mp (show s 0 - s 1 = 0 from
          gap_zero_of_excluded s hs h₀ degLowAllowed 0 h (by decide)),
        sub_eq_zero.mp (show s 1 - s 2 = 0 from
          gap_zero_of_excluded s hs h₀ degLowAllowed 1 h (by decide)),
        sub_eq_zero.mp (show s 2 - s 3 = 0 from
          gap_zero_of_excluded s hs h₀ degLowAllowed 2 h (by decide)),
        sub_eq_zero.mp (show s 3 - s 4 = 0 from
          gap_zero_of_excluded s hs h₀ degLowAllowed 3 h (by decide))⟩
  · rintro (⟨h12,h23,h34,h45⟩ | ⟨h01,h12,h23,h34⟩)
    · left
      intro a ha
      fin_cases a <;> simp_all [gaps, degHighAllowed]
    · right
      intro a ha
      fin_cases a <;> simp_all [gaps, degLowAllowed]

/-- The denominator vanishes exactly when at least five weights coincide. -/
theorem R_eq_L_iff_five_equal (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) :
    R p = L p ↔ ∃ σ : Equiv.Perm V, Antitone (p ∘ σ) ∧ rankFiveEqual (p ∘ σ) := by
  rw [R_eq_L_iff p hp]
  constructor
  · rintro ⟨σ, hs, hd⟩
    exact ⟨σ, hs, (degenerate_values_iff _ hs (fun i => hp (σ i))).mp hd⟩
  · rintro ⟨σ, hs, hd⟩
    exact ⟨σ, hs, (degenerate_values_iff _ hs (fun i => hp (σ i))).mpr hd⟩

end
end WordOrder

#print axioms WordOrder.reference_minimizes
#print axioms WordOrder.ranked_core_equality_iff
#print axioms WordOrder.R_eq_L_iff
#print axioms WordOrder.omega_equality_iff
#print axioms WordOrder.R_eq_L_iff_five_equal
#print axioms WordOrder.ranked_denominator_zero_iff
#print axioms WordOrder.ranked_omega_equality_iff

#print axioms WordOrder.distance_is_shortest
#print axioms WordOrder.random_mean_eq
#print axioms WordOrder.core_bound
