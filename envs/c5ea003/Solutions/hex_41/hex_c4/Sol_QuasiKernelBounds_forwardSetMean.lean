-- Prove2me | solution 1 for QuasiKernelBounds.forwardSetMean
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-09T02:29:24.455069+00:00
-- url     : https://prove2.me/submissions/a8e16bad-693c-44b0-92ba-66d6fc659b84

import Definitions.hex_5b.hex_14.Def_QuasiKernelBoundsForward
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Definitions.hex_5a.hex_50.Def_QuasiKernelBoundsCore
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Sion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/- QuasiKernelBounds.ForwardOrder -/
set_option autoImplicit false

open scoped BigOperators

namespace QuasiKernelBounds

universe u v

/-- Arithmetic mean over all elements of a finite type. -/
noncomputable def flatMean {Ω : Type u} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card Ω : ℝ)

lemma flatMean_mono {Ω : Type u} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    flatMean f ≤ flatMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma flatMean_const {Ω : Type u} [Fintype Ω] [Nonempty Ω] (r : ℝ) :
    flatMean (fun _ : Ω => r) = r := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [flatMean, nsmul_eq_mul, h]

lemma flatMean_equiv {Ω : Type u} {Λ : Type v} [Fintype Ω] [Fintype Λ]
    (e : Ω ≃ Λ) (f : Λ → ℝ) : flatMean (fun x => f (e x)) = flatMean f := by
  unfold flatMean
  rw [Fintype.card_congr e]
  exact congrArg (fun r : ℝ => r / (Fintype.card Λ : ℝ)) (Fintype.sum_equiv e _ _ fun _ => rfl)

lemma flatMean_comm {Ω : Type u} {Λ : Type v} [Fintype Ω] [Fintype Λ] (f : Ω → Λ → ℝ) :
    flatMean (fun x => flatMean (f x)) = flatMean (fun y => flatMean (fun x => f x y)) := by
  simp only [flatMean, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

lemma flatMean_mul_left {Ω : Type u} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    flatMean (fun ω => c * f ω) = c * flatMean f := by
  simp only [flatMean, ← Finset.mul_sum, mul_div_assoc]

lemma flatMean_add_const {Ω : Type u} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (r : ℝ) :
    flatMean (fun x => f x + r) = flatMean f + r := by
  have hh : flatMean (fun _ : Ω => r) = r := flatMean_const r
  simpa only [flatMean, Finset.sum_add_distrib, add_div] using
    congrArg (fun t : ℝ => flatMean f + t) hh

lemma perm_ext_of_compare {j : ℕ} (π ρ : Equiv.Perm (Fin j))
    (h : ∀ x y, π x < π y ↔ ρ x < ρ y) : π = ρ := by
  have hcard : (Finset.univ : Finset (Fin j)).card = j := by simp
  have hmono : StrictMono (fun x => ρ (π.symm x)) := by
    intro x y hxy
    exact (h (π.symm x) (π.symm y)).mp (by simpa using hxy)
  have h₁ := Finset.orderEmbOfFin_unique hcard
    (f := fun x => ρ (π.symm x)) (fun _ => Finset.mem_univ _) hmono
  have h₂ := Finset.orderEmbOfFin_unique hcard
    (f := fun x : Fin j => x) (fun _ => Finset.mem_univ _) strictMono_id
  ext x
  have hx := congrFun (h₁.trans h₂.symm) (π x)
  simpa using congrArg Fin.val hx.symm

/-- Replace the image of a finite family in a linear order by its consecutive ranks. -/
noncomputable def rankEmbedding {α : Type u} [LinearOrder α] {j : ℕ}
    (e : Fin j ↪ α) : Equiv.Perm (Fin j) := by
  let s := Finset.univ.map e
  have hs : s.card = j := by simp [s]
  let p : Fin j → s := fun x => ⟨e x, Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  have hp : Function.Bijective p := by
    constructor
    · intro x y h
      exact e.injective (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, _, he⟩ := Finset.mem_map.mp y.property
      exact ⟨x, Subtype.ext he⟩
  exact (Equiv.ofBijective p hp).trans (s.orderIsoOfFin hs).symm.toEquiv

lemma rankEmbedding_lt_iff {α : Type u} [LinearOrder α] {j : ℕ}
    (e : Fin j ↪ α) (x y : Fin j) : rankEmbedding e x < rankEmbedding e y ↔ e x < e y := by
  let s := Finset.univ.map e
  have hs : s.card = j := by simp [s]
  let x' : s := ⟨e x, Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  let y' : s := ⟨e y, Finset.mem_map.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
  change (s.orderIsoOfFin hs).symm x' < (s.orderIsoOfFin hs).symm y' ↔ x' < y'
  exact (s.orderIsoOfFin hs).symm.lt_iff_lt

/-- Restrict an order of all labels to the labels in the image of an embedding. -/
noncomputable def restrictOrder {j k : ℕ} (e : Fin j ↪ Fin k) (π : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin j) :=
  rankEmbedding (e.trans π.toEmbedding)

lemma restrictOrder_lt_iff {j k : ℕ} (e : Fin j ↪ Fin k) (π : Equiv.Perm (Fin k))
    (x y : Fin j) : restrictOrder e π x < restrictOrder e π y ↔ π (e x) < π (e y) :=
  rankEmbedding_lt_iff _ _ _

private noncomputable def extendOrderPerm {j k : ℕ} (e : Fin j ↪ Fin k)
    (ρ : Equiv.Perm (Fin j)) : Equiv.Perm (Fin k) := by
  classical
  exact ρ.extendDomain (Equiv.ofInjective e e.injective)

private lemma extendOrderPerm_apply {j k : ℕ} (e : Fin j ↪ Fin k)
    (ρ : Equiv.Perm (Fin j)) (x : Fin j) : extendOrderPerm e ρ (e x) = e (ρ x) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image ρ (Equiv.ofInjective e e.injective) x

private lemma restrictOrder_trans {j k : ℕ} (e : Fin j ↪ Fin k)
    (ρ : Equiv.Perm (Fin j)) (π : Equiv.Perm (Fin k)) :
    restrictOrder e ((extendOrderPerm e ρ).trans π) = ρ.trans (restrictOrder e π) := by
  apply perm_ext_of_compare
  intro x y
  simp only [restrictOrder_lt_iff, Equiv.trans_apply, extendOrderPerm_apply]

private def leftTrans {α : Type u} (p : Equiv.Perm α) : Equiv.Perm (Equiv.Perm α) where
  toFun q := p.trans q
  invFun q := p.symm.trans q
  left_inv q := by ext x; simp
  right_inv q := by ext x; simp

private def rightTrans {α : Type u} (p : Equiv.Perm α) : Equiv.Perm (Equiv.Perm α) where
  toFun q := q.trans p
  invFun q := q.trans p.symm
  left_inv q := by ext x; simp
  right_inv q := by ext x; simp

/-- The relative order on any subset of labels is uniform. -/
lemma flatMean_restrictOrder {j k : ℕ} (e : Fin j ↪ Fin k)
    (f : Equiv.Perm (Fin j) → ℝ) :
    flatMean (fun π => f (restrictOrder e π)) = flatMean f := by
  have hρ (ρ : Equiv.Perm (Fin j)) :
      flatMean (fun π => f (ρ.trans (restrictOrder e π))) =
        flatMean (fun π => f (restrictOrder e π)) := by
    simpa only [leftTrans, Equiv.coe_fn_mk, restrictOrder_trans] using
      flatMean_equiv (leftTrans (extendOrderPerm e ρ)) (fun π => f (restrictOrder e π))
  have hπ (π : Equiv.Perm (Fin k)) :
      flatMean (fun ρ : Equiv.Perm (Fin j) => f (ρ.trans (restrictOrder e π))) = flatMean f :=
    flatMean_equiv (rightTrans (restrictOrder e π)) f
  calc
    _ = flatMean (fun ρ : Equiv.Perm (Fin j) => flatMean (fun π => f (ρ.trans (restrictOrder e π)))) := by
      simp_rw [hρ, flatMean_const]
    _ = flatMean (fun π => flatMean (fun ρ : Equiv.Perm (Fin j) => f (ρ.trans (restrictOrder e π)))) :=
      flatMean_comm _
    _ = _ := by simp_rw [hπ, flatMean_const]

end QuasiKernelBounds

/- QuasiKernelBounds.ForwardCounting -/
set_option autoImplicit false

open scoped BigOperators

namespace QuasiKernelBounds.Forward

open BorelGraphMission

universe u
variable {V : Type u} [Fintype V]

noncomputable def arcBit (D : Digraph V) (x y : V) : ℝ := by
  classical exact if D.Arc x y then 1 else 0

lemma arcBit_nonneg (D : Digraph V) (x y : V) : 0 ≤ arcBit D x y := by
  classical unfold arcBit; split <;> norm_num

noncomputable def neighbors (D : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter (D.Adj v)

noncomputable def closedNeighbors (D : Digraph V) (v : V) : Finset V := by
  classical exact insert v (neighbors D v)

noncomputable def degree (D : Digraph V) (v : V) : ℝ := (neighbors D v).card

noncomputable def arcsBetween (D : Digraph V) (S T : Finset V) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ T, arcBit D x y

noncomputable def arcsIn (D : Digraph V) (S : Finset V) : ℝ := arcsBetween D S S

noncomputable def arcCount (D : Digraph V) : ℝ := arcsIn D Finset.univ

lemma arcsIn_nonneg (D : Digraph V) (S : Finset V) : 0 ≤ arcsIn D S :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => arcBit_nonneg D x y

lemma arcCount_nonneg (D : Digraph V) : 0 ≤ arcCount D := arcsIn_nonneg D _

lemma adjacent_symm (D : Digraph V) {x y : V} : D.Adj x y ↔ D.Adj y x := or_comm

@[simp] lemma mem_neighbors (D : Digraph V) (x y : V) : y ∈ neighbors D x ↔ D.Adj x y := by
  classical simp [neighbors]

@[simp] lemma mem_closedNeighbors (D : Digraph V) (x y : V) :
    y ∈ closedNeighbors D x ↔ y = x ∨ D.Adj x y := by
  classical simp [closedNeighbors]

@[simp] lemma not_mem_own_neighbors (D : Digraph V) (x : V) : x ∉ neighbors D x := by
  simp [Digraph.Adj, D.loopless x]

@[simp] lemma mem_own_closedNeighbors (D : Digraph V) (x : V) :
    x ∈ closedNeighbors D x := by simp

lemma closedNeighbors_symm (D : Digraph V) {x y : V} :
    y ∈ closedNeighbors D x ↔ x ∈ closedNeighbors D y := by
  rw [mem_closedNeighbors, mem_closedNeighbors, eq_comm, adjacent_symm D]

lemma card_closedNeighbors (D : Digraph V) (x : V) :
    ((closedNeighbors D x).card : ℝ) = degree D x + 1 := by
  classical simp [degree, closedNeighbors, Finset.card_insert_of_notMem (not_mem_own_neighbors D x)]

lemma degree_nonneg (D : Digraph V) (x : V) : 0 ≤ degree D x := by
  unfold degree
  positivity

noncomputable def adjBit (D : Digraph V) (v w : V) : ℝ := by
  classical exact if D.Adj v w then 1 else 0

lemma degree_eq_sum (D : Digraph V) (v : V) :
    degree D v = ∑ w : V, adjBit D v w := by
  classical simp [degree, neighbors, adjBit]
lemma degree_eq_arcSum (D : Digraph V) (hD : IsOriented D) (v : V) :
    degree D v = ∑ w : V, (arcBit D v w + arcBit D w v) := by
  classical
  rw [degree_eq_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hvw : D.Arc v w
  · simp [Digraph.Adj, adjBit, arcBit, hvw, hD hvw]
  · by_cases hwv : D.Arc w v <;> simp [Digraph.Adj, adjBit, arcBit, hvw, hwv]

lemma sum_degree (D : Digraph V) (hD : IsOriented D) :
    ∑ v : V, degree D v = 2 * arcCount D := by
  classical
  simp_rw [degree_eq_arcSum D hD, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun v w => arcBit D w v)]
  unfold arcCount arcsIn arcsBetween
  ring

lemma mean_degree_eq (D : Digraph V) (hD : IsOriented D) :
    meanUnderlyingDegree D = 2 * arcCount D / (Fintype.card V : ℝ) := by
  classical
  unfold meanUnderlyingDegree
  have h : ((Finset.univ.filter (fun xy : V × V => D.Adj xy.1 xy.2)).card : ℝ) =
      ∑ v : V, degree D v := by
    simp_rw [degree_eq_sum]
    rw [← Fintype.sum_prod_type (f := fun xy : V × V => adjBit D xy.1 xy.2)]
    simp [adjBit]
  dsimp only
  rw [h, sum_degree D hD]

private lemma split_univ_sum [DecidableEq V] (S : Finset V) (f : V → ℝ) :
    (∑ x : V, f x) = (∑ x ∈ S, f x) + ∑ x ∈ Sᶜ, f x := by
  exact (Finset.sum_add_sum_compl S f).symm

lemma arcs_removed (D : Digraph V) (hD : IsOriented D) (S : Finset V) [DecidableEq V] :
    arcCount D - arcsIn D Sᶜ = (∑ x ∈ S, degree D x) - arcsIn D S := by
  classical
  unfold arcCount arcsIn arcsBetween
  rw [split_univ_sum S fun x => ∑ y : V, arcBit D x y]
  simp_rw [split_univ_sum S fun y => arcBit D _ y]
  simp_rw [Finset.sum_add_distrib]
  have h : (∑ x ∈ S, degree D x) =
      (∑ x ∈ S, ∑ y ∈ S, arcBit D x y) +
        (∑ x ∈ S, ∑ y ∈ Sᶜ, arcBit D x y) +
        ((∑ x ∈ S, ∑ y ∈ S, arcBit D y x) +
         ∑ x ∈ S, ∑ y ∈ Sᶜ, arcBit D y x) := by
    simp_rw [degree_eq_arcSum D hD, Finset.sum_add_distrib]
    simp_rw [fun x : V => split_univ_sum S (fun y => arcBit D x y),
      fun x : V => split_univ_sum S (fun y => arcBit D y x),
      Finset.sum_add_distrib]
  rw [h, Finset.sum_comm (s := S) (t := S) (f := fun x y => arcBit D y x),
    Finset.sum_comm (s := S) (t := Sᶜ) (f := fun x y => arcBit D y x)]
  ring

lemma arcs_removed_singleton (D : Digraph V) (hD : IsOriented D) [DecidableEq V]
    (x : V) : arcCount D - arcsIn D ({x}ᶜ) = degree D x := by
  rw [arcs_removed D hD {x}]
  simp [arcsIn, arcsBetween, arcBit, D.loopless x]

lemma arcCount_induce (D : Digraph V) (S : Finset V) :
    arcCount (D.induce (S : Set V)) = arcsIn D S := by
  classical
  unfold arcCount arcsIn arcsBetween
  have hs (f : V → ℝ) :
      (∑ x : (S : Set V), f x) = ∑ x ∈ S, f x := by
    simp [← Finset.sum_attach S f]
  calc
    _ = ∑ x : (S : Set V), ∑ y : (S : Set V), arcBit D x y := rfl
    _ = _ := by
      simp_rw [hs]
      exact hs (fun x => ∑ y ∈ S, arcBit D x y)
/-- Sum of common out-of-pair undirected neighbors, counted once per arc. -/
noncomputable def commonCount (D : Digraph V) : ℝ := by
  classical
  exact ∑ x : V, ∑ y : V, arcBit D x y * ((neighbors D x ∩ neighbors D y).card : ℝ)

lemma commonCount_nonneg (D : Digraph V) : 0 ≤ commonCount D := by
  exact Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (arcBit_nonneg D x y) (Nat.cast_nonneg _)

lemma card_inter_closedNeighbors (D : Digraph V) {x y : V} (hxy : D.Arc x y) :
    letI : DecidableEq V := Classical.decEq V
    ((closedNeighbors D x ∩ closedNeighbors D y).card : ℝ) =
      ((neighbors D x ∩ neighbors D y).card : ℝ) + 2 := by
  classical
  have hne : x ≠ y := fun he => D.loopless x (he ▸ hxy)
  have hxy' : D.Adj x y := Or.inl hxy
  have hyx' : D.Adj y x := Or.inr hxy
  have hs : closedNeighbors D x ∩ closedNeighbors D y =
      insert x (insert y (neighbors D x ∩ neighbors D y)) := by
    ext z
    rcases eq_or_ne z x with rfl | hx
    · simp [hyx']
    · rcases eq_or_ne z y with rfl | hy
      · simp [hxy']
      · simp [hx, hy]
  rw [hs, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · simp
    ring
  · simp [Digraph.Adj, D.loopless]
  · simp [hne, Digraph.Adj, D.loopless]

lemma sum_closedNeighbors (D : Digraph V) (f : V → ℝ) :
    (∑ v : V, ∑ x ∈ closedNeighbors D v, f x) =
      ∑ x : V, (degree D x + 1) * f x := by
  classical
  calc
    _ = ∑ v : V, ∑ x : V, if x ∈ closedNeighbors D v then f x else 0 := by
      simp_rw [← Finset.sum_filter, Finset.filter_univ_mem]
    _ = ∑ x : V, ∑ v : V, if v ∈ closedNeighbors D x then f x else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro v _
      exact if_congr (closedNeighbors_symm D) rfl rfl
    _ = _ := by
      simp_rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul,
        card_closedNeighbors]

lemma sum_arcsIn_closedNeighbors (D : Digraph V) :
    (∑ v : V, arcsIn D (closedNeighbors D v)) = 2 * arcCount D + commonCount D := by
  classical
  have h_expand (v : V) : arcsIn D (closedNeighbors D v) =
      ∑ x : V, ∑ y : V,
        if x ∈ closedNeighbors D v ∧ y ∈ closedNeighbors D v then arcBit D x y else 0 := by
    unfold arcsIn arcsBetween
    rw [← show (∑ x : V, if x ∈ closedNeighbors D v then
          (∑ y ∈ closedNeighbors D v, arcBit D x y) else 0) =
        (∑ x ∈ closedNeighbors D v, ∑ y ∈ closedNeighbors D v, arcBit D x y) by
      rw [← Finset.sum_filter, Finset.filter_univ_mem]]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ closedNeighbors D v
    · simp only [hx, if_true, true_and]
      rw [← Finset.sum_filter, Finset.filter_univ_mem]
    · simp [hx]
  calc
    _ = ∑ v : V, ∑ x : V, ∑ y : V,
        if x ∈ closedNeighbors D v ∧ y ∈ closedNeighbors D v then arcBit D x y else 0 :=
      Finset.sum_congr rfl fun v _ => h_expand v
    _ = ∑ x : V, ∑ y : V, ∑ v : V,
        if v ∈ closedNeighbors D x ∩ closedNeighbors D y then arcBit D x y else 0 := by
      rw [Finset.sum_comm (f := fun v x => ∑ y : V,
        if x ∈ closedNeighbors D v ∧ y ∈ closedNeighbors D v then arcBit D x y else 0)]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro v _
      apply if_congr
      · rw [Finset.mem_inter, ← closedNeighbors_symm D (x := v) (y := x),
          ← closedNeighbors_symm D (x := v) (y := y)]
      · rfl
      · rfl
    _ = ∑ x : V, ∑ y : V,
        (2 * arcBit D x y + arcBit D x y * ((neighbors D x ∩ neighbors D y).card : ℝ)) := by
      simp_rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : D.Arc x y
      · rw [card_inter_closedNeighbors D h]
        ring
      · simp [arcBit, h]
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl

end QuasiKernelBounds.Forward

/- QuasiKernelBounds.KernelBasics -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
@[simp] theorem mem_closedOut (D : Digraph V) (S : Finset V) (y : V) :
    y ∈ closedOut D S ↔ y ∈ S ∨ ∃ x ∈ S, D.Arc x y := by
  classical
  simp [closedOut]

omit [DecidableEq V] in
theorem subset_closedOut (D : Digraph V) (S : Finset V) : S ⊆ closedOut D S :=
  fun _ hx => (mem_closedOut D S _).mpr (Or.inl hx)

omit [DecidableEq V] in
theorem closedOut_mono (D : Digraph V) {S T : Finset V} (hST : S ⊆ T) :
    closedOut D S ⊆ closedOut D T := by
  intro y hy
  rw [mem_closedOut] at hy ⊢
  exact hy.imp (fun h => hST h) (fun ⟨x, hx, hxy⟩ => ⟨x, hST hx, hxy⟩)

abbrev subtypeEmbedding (P : V → Prop) : Subtype P ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

theorem closedOut_induce_map (D : Digraph V) (P : Set V) [DecidablePred (· ∈ P)]
    (T : Finset P) :
    (closedOut (D.induce P) T).map (subtypeEmbedding (· ∈ P)) ⊆
      closedOut D (T.map (subtypeEmbedding (· ∈ P))) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
  rcases (mem_closedOut _ _ _).mp hz with hz | ⟨x,hx,hxz⟩
  · exact subset_closedOut _ _ (Finset.mem_map.mpr ⟨z,hz,rfl⟩)
  · exact (mem_closedOut _ _ _).mpr (Or.inr ⟨x, Finset.mem_map.mpr ⟨x,hx,rfl⟩, hxz⟩)

theorem liftQuasiKernel (D : Digraph V) (I : Finset V)
    (hI : D.IsIndependent (I : Set V)) (T : Finset {x : V // x ∉ closedOut D I})
    (hT : OutwardQuasiKernel (D.induce {x | x ∉ closedOut D I}) T) :
    ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
      T.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Q ∧ I ⊆ closedOut D Q := by
  let R : Set V := {x | x ∉ closedOut D I}
  let emb := subtypeEmbedding (· ∈ R)
  let U := T.map emb
  let Q := U ∪ (I \ closedOut D U)
  have hU : U ⊆ Q := Finset.subset_union_left
  have hUI (x : V) (hx : x ∈ U) : x ∉ closedOut D I := by
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
    exact z.property
  have hCover : I ⊆ closedOut D Q := by
    intro x hx
    by_cases h : x ∈ closedOut D U
    · exact closedOut_mono _ hU h
    · exact subset_closedOut _ _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩))
  have hi : D.IsIndependent (Q : Set V) := by
    intro x y hx hy hxy
    change x ∈ Q at hx
    change y ∈ Q at hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      exact hT.1 ha hb hxy
    · exact (Finset.mem_sdiff.mp hy).2 ((mem_closedOut _ _ _).mpr (Or.inr ⟨x,hx,hxy⟩))
    · exact hUI y hy ((mem_closedOut _ _ _).mpr (Or.inr ⟨x,(Finset.mem_sdiff.mp hx).1,hxy⟩))
    · exact hI (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
  refine ⟨Q, ⟨hi, fun y => ?_⟩, hU, hCover⟩
  by_cases hy : y ∈ closedOut D I
  · exact closedOut_mono D hCover hy
  · let z : R := ⟨y,hy⟩
    have hz := hT.2 z
    have h1 := closedOut_induce_map D R (closedOut (D.induce R) T)
      (Finset.mem_map.mpr ⟨z,hz,rfl⟩)
    have h2 := closedOut_induce_map D R T
    exact closedOut_mono D (h2.trans (closedOut_mono D hU)) h1

/-- Spiro's deletion lemma, with its exact published finite-vertex statement. -/
theorem liftAfterDeletion (n : ℕ) (D : Digraph (Fin n)) (I : Finset (Fin n))
    (hI : D.IsIndependent (I : Set (Fin n)))
    (T : Finset {x : Fin n // x ∉ closedOut D I})
    (hT : OutwardQuasiKernel (D.induce {x | x ∉ closedOut D I}) T) :
    ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      T.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Q ∧ I ⊆ closedOut D Q :=
  liftQuasiKernel D I hI T hT

theorem complement_closedOut_card (D : Digraph V) (I : Finset V) :
    Fintype.card {x : V // x ∉ closedOut D I} = (closedOut D I)ᶜ.card := by
  exact Fintype.card_of_subtype _ (fun x => Finset.mem_compl)

theorem existsOutwardQuasiKernel (D : Digraph V) :
    ∃ Q : Finset V, OutwardQuasiKernel D Q := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W = n →
      ∀ E : Digraph W, ∃ Q : Finset W, OutwardQuasiKernel E Q from h _ V rfl D
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ hn E
    by_cases hW : Nonempty W
    · obtain ⟨x⟩ := hW
      let I : Finset W := {x}
      have hIndependent : E.IsIndependent (I : Set W) := by
        intro a b ha hb
        have hax : a = x := Finset.mem_singleton.mp ha
        have hbx : b = x := Finset.mem_singleton.mp hb
        rw [hax,hbx]
        exact E.loopless x
      let R := {y : W // y ∉ closedOut E I}
      have hR : Fintype.card R < n := by
        rw [← hn, complement_closedOut_card]
        exact (Finset.card_compl_lt_iff_nonempty _).mpr ⟨x, subset_closedOut _ _ (by simp [I])⟩
      obtain ⟨T,hT⟩ := ih _ hR R rfl (E.induce {y | y ∉ closedOut E I})
      obtain ⟨Q,hQ,_,_⟩ := liftQuasiKernel E I hIndependent T hT
      exact ⟨Q,hQ⟩
    · letI : IsEmpty W := not_nonempty_iff.mp hW
      exact ⟨∅, (fun {x} => isEmptyElim x), isEmptyElim⟩

/-- Delete reverse topological singleton pivots and lift the resulting quasi-kernel. -/
theorem acyclic_covered (D : Digraph V) (S : Finset V) (hS : InducedAcyclic D S) :
    ∃ Q, OutwardQuasiKernel D Q ∧ S ⊆ closedOut D Q := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W],
      ∀ (E : Digraph W) (A : Finset W), A.card = n → InducedAcyclic E A →
        ∃ Q, OutwardQuasiKernel E Q ∧ A ⊆ closedOut E Q from h _ V D S rfl hS
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ E A hCard hA
    by_cases hAne : A.Nonempty
    · obtain ⟨rank,hRank⟩ := hA
      obtain ⟨v,hv,hMax⟩ := A.exists_max_image rank hAne
      let I : Finset W := {v}
      let R : Set W := {y | y ∉ closedOut E I}
      let emb := subtypeEmbedding (· ∈ R)
      let rest : Finset R := Finset.univ.filter (fun y => y.val ∈ A.erase v)
      have hRest (y : W) (hy : y ∈ A.erase v) : y ∈ R := by
        intro hOut
        rcases (mem_closedOut _ _ _).mp hOut with hI | ⟨z,hz,hzy⟩
        · exact (Finset.mem_erase.mp hy).1 (Finset.mem_singleton.mp hI)
        · have hz' : z = v := Finset.mem_singleton.mp hz
          subst z
          have hy' := (Finset.mem_erase.mp hy).2
          exact (not_lt_of_ge (hMax y hy')) (hRank hv hy' hzy)
      have hMap : rest.map emb = A.erase v := by
        ext y
        constructor
        · rintro hy
          obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
          exact (Finset.mem_filter.mp hz).2
        · intro hy
          exact Finset.mem_map.mpr ⟨⟨y,hRest y hy⟩,Finset.mem_filter.mpr ⟨by simp,hy⟩,rfl⟩
      have hsmaller : rest.card < n := by
        calc
          rest.card = (rest.map emb).card := (Finset.card_map _).symm
          _ = (A.erase v).card := congrArg Finset.card hMap
          _ < n := hCard ▸ Finset.card_erase_lt_of_mem hv
      have hrestAcyclic : InducedAcyclic (E.induce R) rest := by
        refine ⟨fun y => rank y.val, fun x y hx hy hxy => ?_⟩
        exact hRank (Finset.mem_of_mem_erase ((Finset.mem_filter.mp hx).2))
          (Finset.mem_of_mem_erase ((Finset.mem_filter.mp hy).2)) hxy
      obtain ⟨T,hT,hCovered⟩ := ih _ hsmaller R (E.induce R) rest rfl hrestAcyclic
      have hI : E.IsIndependent (I : Set W) := by
        intro x y hx hy
        have hxv : x = v := Finset.mem_singleton.mp hx
        have hyv : y = v := Finset.mem_singleton.mp hy
        rw [hxv,hyv]
        exact E.loopless v
      obtain ⟨Q,hQ,hTQ,hIQ⟩ := liftQuasiKernel E I hI T hT
      refine ⟨Q,hQ,fun y hy => ?_⟩
      by_cases he : y = v
      · exact hIQ (Finset.mem_singleton.mpr he)
      · have hmem : y ∈ rest.map emb := hMap.symm ▸ Finset.mem_erase.mpr ⟨he,hy⟩
        obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hmem
        have hzm : emb z ∈ (closedOut (E.induce R) T).map emb :=
          Finset.mem_map.mpr ⟨z,hCovered hz,rfl⟩
        exact closedOut_mono E hTQ (closedOut_induce_map E R T hzm)
    · obtain ⟨Q,hQ⟩ := existsOutwardQuasiKernel E
      exact ⟨Q,hQ,(Finset.not_nonempty_iff_eq_empty.mp hAne).symm ▸ Finset.empty_subset _⟩

end QuasiKernelBounds

/- QuasiKernelBounds.Transport -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u v

variable {V : Type u} {W : Type v}

/-- Transport a digraph along a bijection of its vertices. -/
def relabel (e : W ≃ V) (D : Digraph V) : Digraph W where
  Arc x y := D.Arc (e x) (e y)
  loopless x := D.loopless (e x)

@[simp] theorem relabel_arc (e : W ≃ V) (D : Digraph V) (x y : W) :
    (relabel e D).Arc x y ↔ D.Arc (e x) (e y) := Iff.rfl

theorem relabel_oriented_iff (e : W ≃ V) (D : Digraph V) :
    IsOriented (relabel e D) ↔ IsOriented D := by
  constructor
  · intro h x y hxy hyx
    exact h (x := e.symm x) (y := e.symm y) (by simpa) (by simpa)
  · intro h x y hxy
    exact h hxy

theorem relabel_sourceFree_iff (e : W ≃ V) (D : Digraph V) :
    SourceFree (relabel e D) ↔ SourceFree D := by
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h (e.symm y)
    exact ⟨e x,by simpa using hx⟩
  · intro h y
    obtain ⟨x,hx⟩ := h (e y)
    exact ⟨e.symm x,by simpa using hx⟩

@[simp] theorem mem_map_relabel (e : W ≃ V) (S : Finset W) (x : W) :
    e x ∈ S.map e.toEmbedding ↔ x ∈ S := by
  simp [Finset.mem_map_equiv]

variable [Fintype V] [Fintype W]

theorem closedOut_map_relabel (e : W ≃ V) (D : Digraph V) (S : Finset W) :
    (closedOut (relabel e D) S).map e.toEmbedding = closedOut D (S.map e.toEmbedding) := by
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  simp only [mem_map_relabel, mem_closedOut, relabel_arc]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨x,hx,hxy⟩
    exact ⟨e x, (mem_map_relabel e _ _).mpr hx, hxy⟩
  · rintro ⟨x,hx,hxy⟩
    exact ⟨e.symm x, (mem_map_relabel e _ _).mp (by simpa using hx), by simpa using hxy⟩

theorem quasiKernel_relabel_iff (e : W ≃ V) (D : Digraph V) (Q : Finset W) :
    OutwardQuasiKernel (relabel e D) Q ↔ OutwardQuasiKernel D (Q.map e.toEmbedding) := by
  have hmem (y : W) :
      e y ∈ closedOut D (closedOut D (Q.map e.toEmbedding)) ↔
        y ∈ closedOut (relabel e D) (closedOut (relabel e D) Q) := by
    rw [← closedOut_map_relabel, ← closedOut_map_relabel, mem_map_relabel]
  constructor
  · intro h
    refine ⟨?_,fun y => ?_⟩
    · intro x y hx hy hxy
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      exact h.1 ((mem_map_relabel e Q x).mp hx) ((mem_map_relabel e Q y).mp hy) hxy
    · obtain ⟨y,rfl⟩ := e.surjective y
      exact (hmem y).mpr (h.2 y)
  · intro h
    refine ⟨?_,fun y => (hmem y).mp (h.2 (e y))⟩
    intro x y hx hy hxy
    exact h.1 ((mem_map_relabel e Q x).mpr hx) ((mem_map_relabel e Q y).mpr hy) hxy

theorem eligible_relabel_iff (e : W ≃ V) (D : Digraph V) (x : W) :
    Eligible (relabel e D) x ↔ Eligible D (e x) := by
  constructor
  · rintro ⟨Q,hQ,hx⟩
    exact ⟨Q.map e.toEmbedding, (quasiKernel_relabel_iff e D Q).mp hQ,
      (mem_map_relabel _ _ _).mpr hx⟩
  · rintro ⟨Q,hQ,hx⟩
    let R := Q.map e.symm.toEmbedding
    have hmap : R.map e.toEmbedding = Q := by
      ext y
      obtain ⟨y,rfl⟩ := e.surjective y
      simp [R, Finset.mem_map_equiv]
    refine ⟨R,(quasiKernel_relabel_iff e D R).mpr (hmap.symm ▸ hQ),?_⟩
    exact (mem_map_relabel e R x).mp (hmap.symm ▸ hx)

theorem outNeighborsWithin_map_relabel (e : W ≃ V) (D : Digraph V) (S : Finset W) (x : W) :
    (outNeighborsWithin (relabel e D) S x).map e.toEmbedding =
      outNeighborsWithin D (S.map e.toEmbedding) (e x) := by
  classical
  ext y
  obtain ⟨y,rfl⟩ := e.surjective y
  simp [outNeighborsWithin]

/-- Keep one direction of each opposite pair, preserving undirected adjacency. -/
noncomputable def orient (D : Digraph V) : Digraph V where
  Arc x y := D.Arc x y ∧ (¬ D.Arc y x ∨ Fintype.equivFin V x < Fintype.equivFin V y)
  loopless x h := D.loopless x h.1

theorem orient_oriented (D : Digraph V) : IsOriented (orient D) := by
  intro x y hx hy
  exact (hx.2.resolve_left (fun hn => hn hy.1)).not_gt (hy.2.resolve_left (fun hn => hn hx.1))

theorem orient_adj (D : Digraph V) (x y : V) : (orient D).Adj x y ↔ D.Adj x y := by
  constructor
  · rintro (h | h)
    · exact Or.inl h.1
    · exact Or.inr h.1
  · intro h
    by_cases hx : D.Arc x y
    · by_cases hy : D.Arc y x
      · have hne : Fintype.equivFin V x ≠ Fintype.equivFin V y :=
          fun he => D.loopless x ((Fintype.equivFin V).injective he ▸ hx)
        exact (lt_or_gt_of_ne hne).imp (fun h => ⟨hx,Or.inr h⟩) (fun h => ⟨hy,Or.inr h⟩)
      · exact Or.inl ⟨hx,Or.inl hy⟩
    · exact Or.inr ⟨h.resolve_left hx,Or.inl hx⟩

theorem closeOut_orient_subset (D : Digraph V) (S : Finset V) :
    closedOut (orient D) S ⊆ closedOut D S := by
  intro y hy
  rw [mem_closedOut] at hy ⊢
  exact hy.imp id (fun ⟨x,hx,hxy⟩ => ⟨x,hx,hxy.1⟩)

theorem quasiKernel_of_orient (D : Digraph V) (Q : Finset V)
    (hQ : OutwardQuasiKernel (orient D) Q) : OutwardQuasiKernel D Q := by
  refine ⟨?_,fun y => closedOut_mono D (closeOut_orient_subset D Q)
    (closeOut_orient_subset D _ (hQ.2 y))⟩
  intro x y hx hy hxy
  rcases (orient_adj D x y).mpr (Or.inl hxy) with h | h
  · exact hQ.1 hx hy h
  · exact hQ.1 hy hx h

end QuasiKernelBounds

/- QuasiKernelBounds.ForwardCore -/
set_option autoImplicit false

open scoped BigOperators

namespace QuasiKernelBounds.Forward

open BorelGraphMission

universe u v

variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]

lemma card_le_forwardMaximum {k : ℕ} (D : Digraph V) (label : V → Fin k)
    (order : Equiv.Perm (Fin k)) {S : Finset V} (hS : IsForward D label order S) :
    S.card ≤ forwardMaximum D label order := by
  classical
  unfold forwardMaximum
  exact Finset.le_sup (f := Finset.card) (by simp [hS])

lemma exists_forwardMaximum {k : ℕ} (D : Digraph V) (label : V → Fin k)
    (order : Equiv.Perm (Fin k)) :
    ∃ S : Finset V, IsForward D label order S ∧ S.card = forwardMaximum D label order := by
  classical
  let A := (Finset.univ : Finset V).powerset.filter (IsForward D label order)
  have hn : (∅ : Finset V) ∈ A := by simp [A, IsForward]
  obtain ⟨S, hS, hm⟩ := Finset.exists_max_image A Finset.card ⟨∅, hn⟩
  refine ⟨S, (Finset.mem_filter.mp hS).2, ?_⟩
  exact le_antisymm (Finset.le_sup (f := Finset.card) hS) (Finset.sup_le hm)

lemma isForward_independent {k : ℕ} (D : Digraph V) (label : V → Fin k)
    (order : Equiv.Perm (Fin k)) {S : Finset V} (hS : D.IsIndependent (S : Set V)) :
    IsForward D label order S :=
  fun _ _ hx hy harc => (hS hx hy harc).elim

lemma forwardSet_acyclic {k : ℕ} (D : Digraph V) (label : V → Fin k)
    (order : Equiv.Perm (Fin k)) {S : Finset V} (hS : IsForward D label order S) :
    InducedAcyclic D S :=
  ⟨fun x => (order (label x)).val, fun _ _ hx hy hxy => hS hx hy hxy⟩

lemma mean_def {k : ℕ} (D : Digraph V) (label : V → Fin k) :
    meanForwardSet D label = flatMean (fun p => (forwardMaximum D label p : ℝ)) := rfl

lemma lower_bound_acyclic {k : ℕ} (D : Digraph V) (label : V → Fin k) {r : ℝ}
    (h : r ≤ meanForwardSet D label) :
    ∃ S : Finset V, InducedAcyclic D S ∧ r ≤ (S.card : ℝ) := by
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Equiv.Perm (Fin k))) (forwardMaximum D label)
    (Finset.univ_nonempty)
  obtain ⟨S, hS, hcard⟩ := exists_forwardMaximum D label p
  refine ⟨S, forwardSet_acyclic D label p hS, h.trans ?_⟩
  rw [mean_def, ← flatMean_const (Ω := Equiv.Perm (Fin k)) (S.card : ℝ)]
  apply flatMean_mono
  intro i
  have hi := hp i (Finset.mem_univ _)
  exact_mod_cast hi.trans_eq hcard.symm

lemma forwardMaximum_map {j k : ℕ} (e : V ↪ W)
    (D : Digraph V) (G : Digraph W) (lab : V → Fin j) (lab' : W → Fin k)
    (π : Equiv.Perm (Fin j)) (π' : Equiv.Perm (Fin k))
    (h : ∀ S : Finset V, IsForward D lab π S → IsForward G lab' π' (S.map e)) :
    forwardMaximum D lab π ≤ forwardMaximum G lab' π' := by
  obtain ⟨S, hS, hcard⟩ := exists_forwardMaximum D lab π
  rw [← hcard, ← Finset.card_map e]
  exact card_le_forwardMaximum G lab' π' (h S hS)

lemma forward_induce_map {k : ℕ} (D : Digraph V) (T : Finset V) (label : V → Fin k)
    (p : Equiv.Perm (Fin k)) (S : Finset (T : Set V))
    (hS : IsForward (D.induce (T : Set V)) (fun x => label x) p S) :
    IsForward D label p (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  intro a b ha hb harc
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
  exact hS hx hy harc

lemma mean_induce_le {k : ℕ} (D : Digraph V) (T : Finset V) (label : V → Fin k) :
    meanForwardSet (D.induce (T : Set V)) (fun x => label x) ≤ meanForwardSet D label := by
  rw [mean_def, mean_def]
  apply flatMean_mono
  intro p
  exact_mod_cast forwardMaximum_map ⟨Subtype.val, Subtype.val_injective⟩
    (D.induce (T : Set V)) D (fun x => label x) label p p (forward_induce_map D T label p)

lemma mean_induce_add_one_le {k : ℕ} (D : Digraph V) (v : V)
    (T : Finset V) (hT : ∀ x ∈ T, x ≠ v ∧ ¬D.Adj v x) (label : V → Fin k) :
    meanForwardSet (D.induce (T : Set V)) (fun x => label x) + 1 ≤ meanForwardSet D label := by
  classical
  rw [mean_def, mean_def, ← flatMean_add_const]
  apply flatMean_mono
  intro p
  obtain ⟨S, hS, hSc⟩ := exists_forwardMaximum (D.induce (T : Set V))
    (fun x => label x) p
  let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS' := forward_induce_map D T label p S hS
  have hTv : ∀ x ∈ S', x ≠ v ∧ ¬D.Adj v x := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact hT y y.property
  have hF : IsForward D label p (insert v S') := by
    intro x y hx hy hxy
    rcases Finset.mem_insert.mp hx with he | hx'
    · subst x
      rcases Finset.mem_insert.mp hy with he | hy'
      · subst y
        exact (D.loopless _ hxy).elim
      · exact ((hTv y hy').2 (Or.inl hxy)).elim
    · rcases Finset.mem_insert.mp hy with he | hy'
      · subst y
        exact ((hTv x hx').2 (Or.inr hxy)).elim
      · exact hS' hx' hy' hxy

  have hv : v ∉ S' := fun hv => (hTv v hv).1 rfl
  have hnat := card_le_forwardMaximum D label p hF
  rw [Finset.card_insert_of_notMem hv, Finset.card_map, hSc] at hnat
  exact_mod_cast hnat

lemma arcCount_relabel (e : W ≃ V) (D : Digraph V) : arcCount (relabel e D) = arcCount D := by
  unfold arcCount arcsIn arcsBetween
  calc
    _ = ∑ xy : W × W, arcBit (relabel e D) xy.1 xy.2 :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ xy : V × V, arcBit D xy.1 xy.2 :=
      Fintype.sum_equiv (e.prodCongr e) _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

lemma forwardMaximum_relabel {k : ℕ} (e : W ≃ V) (D : Digraph V) (label : V → Fin k)
    (p : Equiv.Perm (Fin k)) :
    forwardMaximum (relabel e D) (label ∘ e) p = forwardMaximum D label p := by
  apply le_antisymm
  · apply forwardMaximum_map e.toEmbedding (relabel e D) D (label ∘ e) label p p
    intro S hS x y hx hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    exact hS hx' hy' hxy
  · apply forwardMaximum_map e.symm.toEmbedding D (relabel e D) label (label ∘ e) p p
    intro S hS x y hx hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    change D.Arc (e (e.symm x')) (e (e.symm y')) at hxy
    simpa only [Function.comp_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using
      hS hx' hy' (by simpa only [Equiv.apply_symm_apply] using hxy)

lemma meanForwardSet_relabel {k : ℕ} (e : W ≃ V) (D : Digraph V) (label : V → Fin k) :
    meanForwardSet (relabel e D) (label ∘ e) = meanForwardSet D label := by
  simp_rw [mean_def, forwardMaximum_relabel]

/-- The auxiliary forward estimate, with a coefficient and a degree offset. -/
def HasForwardBound (g a : ℝ) : Prop :=
  ∀ (n k : ℕ) (D : Digraph (Fin n)) (label : Fin n → Fin k),
    IsOriented D → ProperLabeling D label →
    g*(n : ℝ)^2/(2*arcCount D+a*n) ≤ meanForwardSet D label

lemma proper_relabel {k : ℕ} (e : W ≃ V) {D : Digraph V} {label : V → Fin k}
    (h : ProperLabeling D label) : ProperLabeling (relabel e D) (label ∘ e) :=
  fun _ _ hxy => h hxy

lemma forward_bound_fin {g a : ℝ} {N k : ℕ}
    (h : ∀ n < N, ∀ (j : ℕ) (G : Digraph (Fin n)) (lab : Fin n → Fin j),
      IsOriented G → ProperLabeling G lab →
        g*(n : ℝ)^2/(2*arcCount G + a*n) ≤ meanForwardSet G lab)
    (D : Digraph V) (label : V → Fin k)
    (hcard : Fintype.card V < N) (hD : IsOriented D) (hlabel : ProperLabeling D label) :
    g*(Fintype.card V : ℝ)^2/(2*arcCount D + a*Fintype.card V) ≤ meanForwardSet D label := by
  classical
  let e := (Fintype.equivFin V).symm
  simpa only [arcCount_relabel, meanForwardSet_relabel] using
    h _ hcard k (relabel e D) (label ∘ e) ((relabel_oriented_iff e D).2 hD)
      (proper_relabel e hlabel)

lemma forward_bound_fintype {g a : ℝ} {k : ℕ} (h : HasForwardBound g a)
    (D : Digraph V) (label : V → Fin k) (hD : IsOriented D) (hlabel : ProperLabeling D label) :
    g*(Fintype.card V : ℝ)^2/(2*arcCount D + a*Fintype.card V) ≤ meanForwardSet D label :=
  forward_bound_fin (N := Fintype.card V + 1) (fun n _ => h n)
    D label (Nat.lt_succ_self _) hD hlabel

end QuasiKernelBounds.Forward

/- QuasiKernelBounds.ForwardPriority -/
set_option autoImplicit false

open scoped BigOperators

namespace QuasiKernelBounds

universe u v

lemma flatMean_sum {Ω : Type u} {ι : Type v} [Fintype Ω]
    (S : Finset ι) (f : ι → Ω → ℝ) :
    flatMean (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, flatMean (f i) := by
  simp only [flatMean]
  rw [← Finset.sum_div, Finset.sum_comm]

lemma exists_ge_flatMean {Ω : Type u} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    ∃ x, flatMean f ≤ f x := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image (Finset.univ : Finset Ω) f Finset.univ_nonempty
  refine ⟨x, ?_⟩
  rw [← flatMean_const (Ω := Ω) (f x)]
  exact flatMean_mono fun y => hx y (Finset.mem_univ y)

namespace Forward

open BorelGraphMission

variable {V : Type u} [LinearOrder V] [Fintype V]

/-- The element of a nonempty set with the least permuted priority. -/
noncomputable def priorityMin (π : Equiv.Perm V) (S : Finset V) (hS : S.Nonempty) : V :=
  π.symm ((S.image π).min' (hS.image π))

lemma priorityMin_mem (π : Equiv.Perm V) (S : Finset V) (hS : S.Nonempty) :
    priorityMin π S hS ∈ S := by
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image π) (hS.image π))
  have he' := congrArg π.symm he
  have heq : x = priorityMin π S hS := by simpa [priorityMin] using he'
  exact heq ▸ hx

lemma priorityMin_le (π : Equiv.Perm V) (S : Finset V) (hS : S.Nonempty)
    {x : V} (hx : x ∈ S) : π (priorityMin π S hS) ≤ π x := by
  unfold priorityMin
  rw [Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem π hx)

lemma priorityMin_unique (π : Equiv.Perm V) (S : Finset V) (hS : S.Nonempty)
    {x : V} (hx : x ∈ S) (h : ∀ y ∈ S, π x ≤ π y) : priorityMin π S hS = x :=
  π.injective ((priorityMin_le π S hS hx).antisymm (h _ (priorityMin_mem π S hS)))

lemma priorityMin_of_subset (π : Equiv.Perm V) {S T : Finset V}
    (hs : S.Nonempty) (ht : T.Nonempty) (hST : S ⊆ T)
    (h : priorityMin π T ht ∈ S) : priorityMin π S hs = priorityMin π T ht :=
  priorityMin_unique π S hs h fun y hy => priorityMin_le π T ht (hST hy)

private lemma swap_mem (S : Finset V) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (z : V) :
    Equiv.swap x y z ∈ S ↔ z ∈ S := by
  by_cases hzx : z = x
  · subst z; simp [hx, hy]
  · by_cases hzy : z = y
    · subst z; simp [hx, hy]
    · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]

private def transPriority (q : Equiv.Perm V) : Equiv.Perm (Equiv.Perm V) where
  toFun p := q.trans p
  invFun p := q.symm.trans p
  left_inv p := by ext x; simp
  right_inv p := by ext x; simp

private lemma priorityMin_swap (π : Equiv.Perm V) (S : Finset V) (hS : S.Nonempty)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    priorityMin ((Equiv.swap x y).trans π) S hS =
      Equiv.swap x y (priorityMin π S hS) := by
  apply priorityMin_unique
  · exact (swap_mem S hx hy _).2 (priorityMin_mem π S hS)
  · intro z hz
    simp only [Equiv.trans_apply, Equiv.swap_apply_self]
    exact priorityMin_le π S hS ((swap_mem S hx hy z).2 hz)

private lemma priorityMin_mean_same (S : Finset V) (hS : S.Nonempty)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    flatMean (fun π : Equiv.Perm V => if priorityMin π S hS = x then (1 : ℝ) else 0) =
      flatMean (fun π : Equiv.Perm V => if priorityMin π S hS = y then (1 : ℝ) else 0) := by
  let f := fun π : Equiv.Perm V => if priorityMin π S hS = x then (1 : ℝ) else 0
  have h := flatMean_equiv (transPriority (Equiv.swap x y)) f
  rw [← h]
  apply congrArg flatMean
  funext π
  dsimp [f, transPriority]
  rw [priorityMin_swap π S hS hx hy]
  have he : Equiv.swap x y (priorityMin π S hS) = x ↔ priorityMin π S hS = y := by
    have hxy : Equiv.swap x y y = x := Equiv.swap_apply_right x y
    exact ⟨fun h => (Equiv.swap x y).injective (h.trans hxy.symm),
      fun h => h.symm ▸ hxy⟩
  exact if_congr he rfl rfl

lemma priorityMin_mean_eq (S : Finset V) (hS : S.Nonempty) {x : V} (hx : x ∈ S) :
    flatMean (fun π : Equiv.Perm V => if priorityMin π S hS = x then (1 : ℝ) else 0) =
      1 / (S.card : ℝ) := by
  let v := fun z : V => flatMean (fun π : Equiv.Perm V =>
    if priorityMin π S hS = z then (1 : ℝ) else 0)
  have hS' : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have he : (∑ z ∈ S, v z) = 1 := by
    dsimp [v]
    rw [← flatMean_sum]
    trans flatMean (fun _ : Equiv.Perm V => (1 : ℝ))
    · apply congrArg flatMean
      funext π
      simp [priorityMin_mem π S hS, eq_comm]
    · exact flatMean_const _
  have he' : (∑ z ∈ S, v z) = (S.card : ℝ) * v x := by
    calc
      _ = ∑ y ∈ S, v x := Finset.sum_congr rfl fun y hy => priorityMin_mean_same S hS hy hx
      _ = _ := by simp [nsmul_eq_mul]
  apply (eq_div_iff hS'.ne').2
  rw [mul_comm]
  exact he'.symm.trans he

lemma priorityMin_mean_mem (S : Finset V) (hS : S.Nonempty) {T : Finset V} (hTS : T ⊆ S) :
    flatMean (fun π : Equiv.Perm V => if priorityMin π S hS ∈ T then (1 : ℝ) else 0) =
      (T.card : ℝ) / (S.card : ℝ) := by
  have he (π : Equiv.Perm V) : (if priorityMin π S hS ∈ T then (1 : ℝ) else 0) =
      ∑ z ∈ T, if priorityMin π S hS = z then (1 : ℝ) else 0 := by
    simp [eq_comm]
  simp_rw [he]
  rw [flatMean_sum]
  calc
    _ = ∑ z ∈ T, (1 : ℝ) / S.card :=
      Finset.sum_congr rfl fun z hz => priorityMin_mean_eq S hS (hTS hz)
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

end Forward
end QuasiKernelBounds

/- QuasiKernelBounds.SamplerLaw -/
set_option autoImplicit false

namespace QuasiKernelBounds

open scoped BigOperators

/-- A probability law on a finite type, represented by its real point masses. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ mass ω
  sum_one : ∑ ω, mass ω = 1

namespace FiniteLaw

variable {Ω Υ : Type*} [Fintype Ω] [Fintype Υ]

/-- The expectation of a real statistic under a finite probability law. -/
def mean (law : FiniteLaw Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω, law.mass ω * f ω

noncomputable def prob (law : FiniteLaw Ω) (event : Ω → Prop) : ℝ := by
  classical
  exact law.mean fun ω => if event ω then 1 else 0

theorem mean_nonneg (law : FiniteLaw Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ law.mean f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (law.nonneg ω) (hf ω)

theorem mean_mono (law : FiniteLaw Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    law.mean f ≤ law.mean g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (law.nonneg ω)

@[simp] theorem mean_const (law : FiniteLaw Ω) (a : ℝ) : law.mean (fun _ => a) = a := by
  simp [mean, ← Finset.sum_mul, law.sum_one]

theorem mean_add (law : FiniteLaw Ω) (f g : Ω → ℝ) :
    law.mean (fun ω => f ω + g ω) = law.mean f + law.mean g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_mul_left (law : FiniteLaw Ω) (f : Ω → ℝ) (a : ℝ) :
    law.mean (fun ω => a * f ω) = a * law.mean f := by
  simp [mean, Finset.mul_sum, mul_left_comm]

theorem mean_comm (law : FiniteLaw Ω) (other : FiniteLaw Υ) (f : Ω → Υ → ℝ) :
    law.mean (fun x => other.mean (fun y => f x y)) =
      other.mean (fun y => law.mean (fun x => f x y)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem mean_congr (law : FiniteLaw Ω) {f g : Ω → ℝ}
    (h : ∀ ω, 0 < law.mass ω → f ω = g ω) : law.mean f = law.mean g := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases eq_or_lt_of_le (law.nonneg ω) with h0 | h0
  · simp [← h0]
  · rw [h ω h0]

theorem prob_nonneg (law : FiniteLaw Ω) (event : Ω → Prop) : 0 ≤ law.prob event := by
  classical
  apply law.mean_nonneg
  intro ω
  split_ifs <;> norm_num

theorem prob_le_one (law : FiniteLaw Ω) (event : Ω → Prop) : law.prob event ≤ 1 := by
  classical
  rw [← law.mean_const 1]
  apply law.mean_mono
  intro ω
  split_ifs <;> norm_num

theorem prob_mono (law : FiniteLaw Ω) {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) :
    law.prob p ≤ law.prob q := by
  classical
  apply law.mean_mono
  intro ω
  by_cases hp : p ω
  · simp [hp, h ω hp]
  · by_cases hq : q ω <;> simp [hp, hq]

theorem prob_congr (law : FiniteLaw Ω) {p q : Ω → Prop}
    (h : ∀ ω, 0 < law.mass ω → (p ω ↔ q ω)) : law.prob p = law.prob q := by
  classical
  apply law.mean_congr
  intro ω hω
  simp [h ω hω]

theorem prob_or_le (law : FiniteLaw Ω) (p q : Ω → Prop) :
    law.prob (fun ω => p ω ∨ q ω) ≤ law.prob p + law.prob q := by
  classical
  rw [prob, prob, prob, ← law.mean_add]
  apply law.mean_mono
  intro ω
  by_cases hp : p ω <;> by_cases hq : q ω <;> simp [hp, hq]

noncomputable def uniform [Nonempty Ω] : FiniteLaw Ω where
  mass := fun _ => 1 / Fintype.card Ω
  nonneg := fun _ => by positivity
  sum_one := by
    have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [nsmul_eq_mul, h]

theorem uniform_mean [Nonempty Ω] (f : Ω → ℝ) :
    (uniform : FiniteLaw Ω).mean f = (∑ ω, f ω) / Fintype.card Ω := by
  simp_rw [mean, uniform, one_div, ← Finset.mul_sum, div_eq_inv_mul]

/-- Draw the second component according to a law depending on the first draw. -/
def join {X : Ω → Type*} [∀ ω, Fintype (X ω)]
    (law : FiniteLaw Ω) (next : ∀ ω, FiniteLaw (X ω)) : FiniteLaw (Σ ω, X ω) where
  mass := fun x => law.mass x.1 * (next x.1).mass x.2
  nonneg := fun x => mul_nonneg (law.nonneg x.1) ((next x.1).nonneg x.2)
  sum_one := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, (next _).sum_one, mul_one]
    exact law.sum_one

theorem mean_join {X : Ω → Type*} [∀ ω, Fintype (X ω)]
    (law : FiniteLaw Ω) (next : ∀ ω, FiniteLaw (X ω)) (f : (Σ ω, X ω) → ℝ) :
    (law.join next).mean f = law.mean (fun ω => (next ω).mean (fun x => f ⟨ω, x⟩)) := by
  rw [mean, Fintype.sum_sigma]
  simp_rw [join, mul_assoc, ← Finset.mul_sum]
  rfl

/-- Transport a law along a finite-valued function. -/
noncomputable def map (law : FiniteLaw Ω) (f : Ω → Υ) : FiniteLaw Υ := by
  classical
  refine ⟨fun y => law.prob (fun x => f x = y), fun y => law.prob_nonneg _, ?_⟩
  simp_rw [prob, mean]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h (x : Ω) : (∑ y : Υ, if f x = y then (1 : ℝ) else 0) = 1 := by
    simp [eq_comm]
  simp_rw [h, mul_one]
  exact law.sum_one

theorem mean_map (law : FiniteLaw Ω) (f : Ω → Υ) (v : Υ → ℝ) :
    (law.map f).mean v = law.mean (fun x => v (f x)) := by
  classical
  simp_rw [mean, map, prob, mean, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [ite_mul, one_mul, zero_mul]
  simp [eq_comm]

end FiniteLaw

end QuasiKernelBounds

/- QuasiKernelBounds.ForwardNumeric -/
set_option autoImplicit false

open scoped BigOperators

namespace QuasiKernelBounds.FiniteLaw

universe u v

variable {Ω : Type u} [Fintype Ω]

lemma mean_le_on_support (law : FiniteLaw Ω) {f g : Ω → ℝ}
    (h : ∀ ω, 0 < law.mass ω → f ω ≤ g ω) : law.mean f ≤ law.mean g := by
  apply Finset.sum_le_sum
  intro ω _
  rcases eq_or_lt_of_le (law.nonneg ω) with he | hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h ω hp) hp.le

lemma mean_sub (law : FiniteLaw Ω) (f g : Ω → ℝ) :
    law.mean (fun ω => f ω - g ω) = law.mean f - law.mean g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

lemma mean_sum (law : FiniteLaw Ω) {ι : Type v} (s : Finset ι) (f : ι → Ω → ℝ) :
    law.mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, law.mean (f i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

lemma mean_sq_div (law : FiniteLaw Ω) (x z : Ω → ℝ) (hz : ∀ ω, 0 ≤ z ω)
    (hzero : ∀ ω, z ω = 0 → x ω = 0) :
    law.mean x ^ 2 / law.mean z ≤ law.mean (fun ω => x ω ^ 2 / z ω) := by
  have h :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset Ω)
      (r := fun ω => law.mass ω * x ω)
      (f := fun ω => law.mass ω * (x ω ^ 2 / z ω))
      (g := fun ω => law.mass ω * z ω)
      (fun ω _ => mul_nonneg (law.nonneg ω) (div_nonneg (sq_nonneg _) (hz ω)))
      (fun ω _ => mul_nonneg (law.nonneg ω) (hz ω))
      (fun ω _ => by
        by_cases h0 : z ω = 0
        · simp [h0, hzero ω h0]
        · field_simp
          <;> ring_nf
          <;> rfl)
  exact div_le_of_le_mul₀ (law.mean_nonneg hz)
    (law.mean_nonneg fun ω => div_nonneg (sq_nonneg _) (hz ω)) h

end QuasiKernelBounds.FiniteLaw

namespace QuasiKernelBounds.Forward

noncomputable def stepGain : ℝ := 1 / 1000000

lemma stepGain_pos : 0 < stepGain := by norm_num [stepGain]

noncomputable def sampleSlack (g : ℝ) : ℝ := 1 / (1000 * g)

lemma tangent_aux (x z b : ℝ) (hz : 0 ≤ z) (hzero : z = 0 → x = 0) :
    (2 * x * b - z) ≤ b^2 * (x^2 / z) := by
  rcases eq_or_lt_of_le hz with he | hp
  · simp [← he, hzero he.symm]
  · rw [← mul_div_assoc, le_div_iff₀ hp]
    nlinarith only [sq_nonneg (b*x-z)]

/-- Tangent inequality for the quadratic-over-linear bound after deleting vertices. -/
lemma quotient_tangent (g a n d n' m' : ℝ)
    (hg : 0 ≤ g) (ha : 0 < a) (hd : 0 ≤ d) (hn' : 0 ≤ n') (hm' : 0 ≤ m') :
    g*n/(d+a) - g*n'^2/(2*m'+a*n') ≤
      g/(d+a)^2 * ((2*d+a)*(n-n')-(d*n-2*m')) := by
  have hb : 0 < d+a := by positivity
  let z := 2*m'+a*n'
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzero : z=0 → n'=0 := by
    intro he
    have hna : 0 ≤ a*n' := mul_nonneg ha.le hn'
    have hz' : 2*m'+a*n' = 0 := he
    rcases mul_eq_zero.mp (show a*n'=0 by linarith) with e | e
    · exact (ha.ne' e).elim
    · exact e
  have ht := tangent_aux n' z (d+a) hz hzero
  have ht' := mul_le_mul_of_nonneg_left ht hg
  have hbd : 0 < (d+a)^2 := by positivity
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hbd).2
  rw [sub_mul]
  have he : (g * n / (d+a)) * (d+a)^2 = g*n*(d+a) := by field_simp <;> ring
  rw [he]
  change g*n*(d+a) - g*n'^2/z*(d+a)^2 ≤ _
  have h₁ : g*(2*n'*(d+a)-z) ≤ g*n'^2/z*(d+a)^2 := by
    calc
       _ ≤ g*((d+a)^2*(n'^2/z)) := ht'
       _ = _ := by ring
  dsimp [z] at *
  linarith only [h₁,
    show g*n*(d+a) - g*(2*n'*(d+a)-(2*m'+a*n')) =
      g*((2*d+a)*(n-n')-(d*n-2*m')) by ring]

/-- Comparing the old and new estimates in a violating graph forces a large degree. -/
lemma violation_dense {g a a' d : ℝ}
    (hg : 1 ≤ g) (ha : 1 ≤ a) (hshift : 4*a ≤ a') (hshift₂ : 100*(g+1) ≤ a')
    (hd : 0 ≤ d) (h : g/(d+a) < (g+stepGain)/(d+a')) :
    a' < 2 * stepGain / g * d ∧ 10000*g < d := by
  have hg0 : 0 < g := by positivity
  have ha' : 0 < a' := by linarith
  have hcross := (div_lt_div_iff₀ (by positivity : 0 < d+a) (by positivity : 0 < d+a')).mp h
  have hsmall : g+stepGain ≤ 2*g := by norm_num [stepGain]; linarith
  have hab : (g+stepGain)*a ≤ g*a'/2 := by
    have h₁ := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ a)
    have h₂ := mul_le_mul_of_nonneg_left hshift hg0.le
    linarith
  have hmain : a'*g < 2*stepGain*d := by nlinarith only [hcross, hab]
  have hdense : a' < 2 * stepGain / g * d := by
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ hg0).2 hmain
  refine ⟨hdense, ?_⟩
  norm_num [stepGain] at hmain
  have hprod := mul_le_mul_of_nonneg_right hshift₂ hg0.le
  have hgg : g ≤ g^2 := by nlinarith only [mul_nonneg hg0.le (sub_nonneg.2 hg)]
  nlinarith only [hprod, hmain, hgg, hg]

/-- The numerical estimates in the summation over closed neighborhoods. -/
lemma common_lower_of_tangent {n g d a' common : ℝ}
    (hn : 0 < n) (hg : 1 ≤ g) (hd : 10000*g < d) (ha' : 0 ≤ a')
    (hsmall : a' < (2*stepGain / g)*d)
    (ht : n*(d+a')^2/(g+stepGain) <
      n*a'*(2*d+2+a'/2)+2*n*d+2*common) :
    n*d^2/(4*g) < common := by
  have hg0 : 0 < g := by positivity
  have hd0 : 0 < d := by linarith
  have hge : 0 < g+stepGain := add_pos hg0 stepGain_pos
  have hgquarter : (3/4 : ℝ) * (g+stepGain) ≤ g := by norm_num [stepGain]; linarith
  have hnq : 0 ≤ n*d^2 := by positivity
  have hleft' : ((3/4 : ℝ)*(n*d^2))/g ≤ n*(d+a')^2/(g+stepGain) := by

    apply (div_le_div_iff₀ hg0 hge).2
    have h₁ := mul_le_mul_of_nonneg_right hgquarter hnq
    have h₂ : n*d^2 ≤ n*(d+a')^2 := by gcongr; linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ hg0.le
    nlinarith only [h₁,h₃]
  have hleft : (3/4 : ℝ)*(n*d^2/g) ≤ n*(d+a')^2/(g+stepGain) := by
    simpa only [mul_div_assoc] using hleft'
  have hs : a'*g ≤ 2*stepGain*d := by
    rw [div_mul_eq_mul_div] at hsmall
    exact ((lt_div_iff₀ hg0).mp hsmall).le
  have hsmall' : a' ≤ d := by
    have hgStep : 2*stepGain ≤ g := by norm_num [stepGain]; linarith
    have hstep := mul_le_mul_of_nonneg_right hgStep hd0.le
    exact (mul_le_mul_iff_left₀ hg0).1 (hs.trans (show 2*stepGain*d ≤ d*g by simpa only [mul_comm d g] using hstep))
  have hfactor : 2*d+2+a'/2 ≤ 3*d := by linarith
  have hmid : n*a'*(2*d+2+a'/2) ≤ 6*stepGain*(n*d^2/g) := by
    calc
      _ ≤ n*a'*(3*d) := mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ ≤ (6*stepGain*(n*d^2))/g := by
    
        apply (le_div_iff₀ hg0).2
        have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ 3*n*d by positivity)
        nlinarith only [hh]
      _ = _ := by ring
  have hright' : 2*n*d ≤ ((1/5000 : ℝ)*(n*d^2))/g := by

    apply (le_div_iff₀ hg0).2
    have hh := mul_le_mul_of_nonneg_right hd.le (show 0 ≤ n*d by positivity)
    nlinarith only [hh]
  have hright : 2*n*d ≤ (1/5000 : ℝ)*(n*d^2/g) := by
    simpa only [mul_div_assoc] using hright'
  have hcoeff : 6*stepGain + 1/5000 ≤ (1/4 : ℝ) := by norm_num [stepGain]
  have hsum := mul_le_mul_of_nonneg_right hcoeff (div_nonneg hnq hg0.le)
  rw [add_mul] at hsum
  have he : n*d^2/(4*g) = (1/4 : ℝ)*(n*d^2/g) := by ring
  nlinarith only [ht,hleft,hmid,hright,hsum,he]


/-- The loss to cross-class arcs dominates the losses incurred in sampling. -/
lemma sampled_ratio_lower {n d g a q B j r : ℝ} (hn : 0 < n) (hd : 0 < d) (hg : 1 ≤ g)
    (ha : 1 ≤ a) (hq : 0 < q) (hB : 100000*g*(a+1) ≤ B)
    (hqlo : B/2 ≤ q*d) (hjlo : (1-sampleSlack g)*(q*n) ≤ j) (hjhi : j ≤ q*n)
    (hr0 : 0 ≤ r)
    (hr : 2*r ≤ (q*n)*(q*d)*(1+sampleSlack g)*(1-1/(8*g))) :
    (g+1/10)*n/d ≤ g*j^2/(2*r+a*j) := by
  have hg0 : 0 < g := by linarith
  have ha0 : 0 < a := by linarith
  let Q := q*n
  let P := q*d
  let s := sampleSlack g
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hs : s*g = 1/1000 := by
    dsimp [s, sampleSlack]
    field_simp
  have hs0 : 0 ≤ s := by dsimp [s, sampleSlack]; positivity
  have hs1 : s ≤ 1/1000 := by
    have hh := mul_le_mul_of_nonneg_left hg hs0
    linarith only [hh, hs]
  have hj0 : 0 < j := (mul_pos (by linarith only [hs1]) hQ).trans_le hjlo
  have hden : 0 < 2*r+a*j := by positivity
  have hctl : 50000*g*a ≤ P := by
    have hh : 0 ≤ g := hg0.le
    change B/2 ≤ P at hqlo
    nlinarith only [hB,hqlo,hh]
  have hpenalty : a*j ≤ Q*P/(50000*g) := by
    apply (le_div_iff₀ (by positivity : 0 < 50000*g)).2
    calc
      a*j*(50000*g) ≤ a*Q*(50000*g) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjhi ha0.le) (by positivity)
      _ = Q*(50000*g*a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hctl hQ.le
  have hg8 : 0 < 8*g := by positivity
  have hfrac0 : 0 ≤ 1/(8*g) := by positivity
  have hcoeff : (1+s)*(1-1/(8*g)) + 1/(50000*g) ≤ 1-3/(25*g) := by
    have hgone : (1/(8*g))*g = 1/8 := by field_simp
    have hgtwo : (1/(50000*g))*g = 1/50000 := by field_simp
    have hgthree : (3/(25*g))*g = 3/25 := by field_simp
    have hpos : 0 ≤ s*(1/(8*g))*g := by positivity
    apply (mul_le_mul_iff_left₀ hg0).1
    nlinarith only [hs, hgone, hgtwo, hgthree, hpos]
  have hdenUpper : 2*r+a*j ≤ Q*P*(1-3/(25*g)) := by
    change 2*r ≤ Q*P*(1+s)*(1-1/(8*g)) at hr
    have hh := mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hQ.le hP.le)
    rw [mul_add, ← mul_div_assoc, mul_one, ← mul_assoc] at hh
    linarith only [hr, hpenalty, hh]
  have hnumLower : (g-1/500)*Q^2 ≤ g*j^2 := by
    have hsmall : 0 ≤ (1-s)*Q := mul_nonneg (by linarith only [hs1]) hQ.le
    have hSq : ((1-s)*Q)^2 ≤ j^2 := by gcongr
    have hpoly : g-1/500 ≤ g*(1-s)^2 := by
      nlinarith only [hs, mul_nonneg hg0.le (sq_nonneg s)]
    have h1 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg Q)
    have h2 := mul_le_mul_of_nonneg_left hSq hg0.le
    linarith only [h1,h2, show g*(1-s)^2*Q^2 = g*((1-s)*Q)^2 by ring]
  have grow : (g+1/10)*(1-3/(25*g)) ≤ g-1/500 := by
    have hx : (3/(25*g))*g = 3/25 := by field_simp
    have hp : 0 ≤ 3/(25*g) := by positivity
    nlinarith only [hx,hp]
  have hf : (g+1/10)*n/d* (Q*P*(1-3/(25*g))) = ((g+1/10)*(1-3/(25*g)))*Q^2 := by
    dsimp [Q,P]
    field_simp
    <;> ring
  apply (le_div_iff₀ hden).2
  calc
    _ ≤ (g+1/10)*n/d * (Q*P*(1-3/(25*g))) :=
      mul_le_mul_of_nonneg_left hdenUpper (by positivity)
    _ = _ := hf
    _ ≤ (g-1/500)*Q^2 := mul_le_mul_of_nonneg_right grow (sq_nonneg Q)
    _ ≤ _ := hnumLower

end QuasiKernelBounds.Forward

/- QuasiKernelBounds.ForwardPartition -/
set_option autoImplicit false

open scoped BigOperators

namespace QuasiKernelBounds.Forward

open BorelGraphMission

universe u v

variable {V : Type u} [Fintype V] [LinearOrder V]

noncomputable def center (D : Digraph V) (π : Equiv.Perm V) (x : V) : V :=
  priorityMin π (closedNeighbors D x) ⟨x, mem_own_closedNeighbors D x⟩

lemma center_mem (D : Digraph V) (π : Equiv.Perm V) (x : V) :
    center D π x ∈ closedNeighbors D x :=
  priorityMin_mem _ _ _

lemma center_le (D : Digraph V) (π : Equiv.Perm V) {x y : V}
    (hy : y ∈ closedNeighbors D x) : π (center D π x) ≤ π y :=
  priorityMin_le _ _ _ hy

lemma card_center_class_le (D : Digraph V) (π : Equiv.Perm V) (v : V) :
    Fintype.card {x // center D π x = v} ≤ (closedNeighbors D v).card := by
  let map : {x // center D π x = v} → closedNeighbors D v := fun x =>
    ⟨x.val, (closedNeighbors_symm D).mp (by simpa only [x.property] using center_mem D π x.val)⟩
  exact Fintype.card_coe (closedNeighbors D v) ▸ Fintype.card_le_of_injective map
    (fun _ _ h => Subtype.ext (congrArg (fun y : closedNeighbors D v => (y : V)) h))

/-- A local minimum of the randomly permuted priorities is an independent set. -/
noncomputable def localMinima (D : Digraph V) (π : Equiv.Perm V) : Finset V :=
  Finset.univ.filter (fun x => center D π x = x)

lemma localMinima_independent (D : Digraph V) (π : Equiv.Perm V) :
    D.IsIndependent (localMinima D π : Set V) := by
  intro x y hx hy ha
  have hxc : center D π x = x := (Finset.mem_filter.mp hx).2
  have hyc : center D π y = y := (Finset.mem_filter.mp hy).2
  have hx' : x ∈ closedNeighbors D y := (mem_closedNeighbors D y x).2 (Or.inr (Or.inr ha))
  have hy' : y ∈ closedNeighbors D x := (mem_closedNeighbors D x y).2 (Or.inr (Or.inl ha))
  have hle₁ := center_le D π hy'
  have hle₂ := center_le D π hx'
  rw [hxc] at hle₁
  rw [hyc] at hle₂
  have he := π.injective (hle₁.antisymm hle₂)
  exact D.loopless x (he ▸ ha)

lemma carowei (D : Digraph V) (hD : IsOriented D) :
    ∃ S : Finset V, D.IsIndependent (S : Set V) ∧
      (Fintype.card V : ℝ)^2 / (2 * arcCount D + Fintype.card V) ≤ (S.card : ℝ) := by
  obtain ⟨π, hπ⟩ := exists_ge_flatMean (fun π : Equiv.Perm V => (localMinima D π).card)
  refine ⟨localMinima D π, localMinima_independent D π, ?_⟩
  have hmean : flatMean (fun π : Equiv.Perm V => ((localMinima D π).card : ℝ)) =
      ∑ x : V, 1 / (degree D x + 1) := by
    simp_rw [localMinima, Finset.natCast_card_filter]
    rw [flatMean_sum]
    apply Finset.sum_congr rfl
    intro x _
    unfold center
    rw [priorityMin_mean_eq _ _ (mem_own_closedNeighbors D x), card_closedNeighbors]
  have hcs := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset V)
    (fun _ => (1 : ℝ)) (g := fun x => degree D x + 1)
    (fun x _ => by linarith [degree_nonneg D x])
  simp only [Finset.sum_const, Finset.card_univ, nsmul_one, one_pow, Finset.sum_add_distrib,
    sum_degree D hD] at hcs
  exact hcs.trans (hmean ▸ hπ)

lemma one_one_bound : HasForwardBound 1 1 := by
  intro n k D label hD _
  obtain ⟨S, hS, hs⟩ := carowei D hD
  rw [mean_def, one_mul, one_mul]
  simp only [Fintype.card_fin] at hs
  apply hs.trans
  change (S.card : ℝ) ≤ flatMean (fun p => (forwardMaximum D label p : ℝ))
  rw [← flatMean_const (Ω := Equiv.Perm (Fin k)) (S.card : ℝ)]
  apply flatMean_mono
  intro p
  exact_mod_cast card_le_forwardMaximum D label p (isForward_independent D label p hS)

def crossGraph {C : Type v} (D : Digraph V) (classOf : V → C) : Digraph V where
  Arc x y := D.Arc x y ∧ classOf x ≠ classOf y
  loopless x h := D.loopless x h.1

lemma crossGraph_oriented {C : Type v} (D : Digraph V) (hD : IsOriented D)
    (classOf : V → C) : IsOriented (crossGraph D classOf) :=
  fun _ _ hxy hyx => hD hxy.1 hyx.1

lemma crossGraph_proper {C : Type v} (D : Digraph V) (classOf : V → C)
    {k : ℕ} {label : V → Fin k} (hlabel : ProperLabeling D label) :
    ProperLabeling (crossGraph D classOf) label :=
  fun _ _ hxy => hlabel hxy.1

private noncomputable def sameClassArcs (D : Digraph V) (π : Equiv.Perm V) : ℝ :=
  ∑ x : V, ∑ y : V, arcBit D x y * (if center D π x = center D π y then 1 else 0)

private lemma arcCount_crossGraph_center (D : Digraph V) (π : Equiv.Perm V) :
    arcCount (crossGraph D (center D π)) = arcCount D - sameClassArcs D π := by
  unfold arcCount arcsIn arcsBetween sameClassArcs
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  classical
  by_cases h : center D π x = center D π y
  · simp [crossGraph, arcBit, h]
  · simp [crossGraph, arcBit, h]

private lemma center_eq_of_priorityMin_common (D : Digraph V) (π : Equiv.Perm V) (x y : V)
    (hU : (closedNeighbors D x ∪ closedNeighbors D y).Nonempty)
    (h : priorityMin π (closedNeighbors D x ∪ closedNeighbors D y) hU ∈
      neighbors D x ∩ neighbors D y) : center D π x = center D π y := by
  have hx := (Finset.mem_inter.mp h).1
  have hy := (Finset.mem_inter.mp h).2
  exact (priorityMin_of_subset π _ hU Finset.subset_union_left
      ((mem_closedNeighbors D x _).2 (Or.inr ((mem_neighbors D x _).1 hx)))).trans
    (priorityMin_of_subset π _ hU Finset.subset_union_right
      ((mem_closedNeighbors D y _).2 (Or.inr ((mem_neighbors D y _).1 hy)))).symm

private lemma center_probability_lower (D : Digraph V) {d : ℝ} (hd : 0 < d)
    (hΔ : ∀ v, degree D v + 1 ≤ 3*d/2) (x y : V) :
    ((neighbors D x ∩ neighbors D y).card : ℝ) / (3*d) ≤
      flatMean (fun π : Equiv.Perm V => if center D π x = center D π y then (1 : ℝ) else 0) := by
  let U := closedNeighbors D x ∪ closedNeighbors D y
  have hU : U.Nonempty := ⟨x, Finset.mem_union_left _ (mem_own_closedNeighbors D x)⟩
  have hU0 : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hU
  have hU' : (U.card : ℝ) ≤ 3*d := by
    have hcard : (U.card : ℝ) ≤ (closedNeighbors D x).card + (closedNeighbors D y).card := by
      exact_mod_cast Finset.card_union_le (closedNeighbors D x) (closedNeighbors D y)
    linarith only [hcard, card_closedNeighbors D x, card_closedNeighbors D y, hΔ x, hΔ y]
  have hsubset : neighbors D x ∩ neighbors D y ⊆ U := by
    intro z hz
    have hzx := (Finset.mem_inter.mp hz).1
    exact Finset.mem_union_left _ ((mem_closedNeighbors D x z).2 (Or.inr ((mem_neighbors D x z).1 hzx)))
  calc
    _ ≤ ((neighbors D x ∩ neighbors D y).card : ℝ) / (U.card : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hU0 hU'
    _ = flatMean (fun π : Equiv.Perm V =>
        if priorityMin π U hU ∈ neighbors D x ∩ neighbors D y then (1 : ℝ) else 0) :=
      (priorityMin_mean_mem U hU hsubset).symm
    _ ≤ _ := by
      apply flatMean_mono
      intro π
      by_cases hs : priorityMin π U hU ∈ neighbors D x ∩ neighbors D y
      · simp [hs, center_eq_of_priorityMin_common D π x y hU hs]
      · simp only [hs, if_false]
        split <;> norm_num

/-- There is a fixed center partition with the required number of internal arcs. -/
lemma exists_center_partition (D : Digraph V) {d g : ℝ}
    (hg : 0 < g) (hd : 0 < d) (hΔ : ∀ v, degree D v + 1 ≤ 3*d/2)
    (hm : d * (Fintype.card V : ℝ) = 2 * arcCount D)
    (hC : (Fintype.card V : ℝ) * d^2 / (4*g) ≤ commonCount D) :
    ∃ π : Equiv.Perm V,
      arcCount (crossGraph D (center D π)) ≤ arcCount D * (1 - 1/(8*g)) := by
  classical
  obtain ⟨π, hπ⟩ := exists_ge_flatMean (sameClassArcs D)
  refine ⟨π, ?_⟩
  rw [arcCount_crossGraph_center]
  have hInner : commonCount D / (3*d) ≤ flatMean (sameClassArcs D) := by
    unfold commonCount sameClassArcs
    simp_rw [Finset.sum_div, flatMean_sum, flatMean_mul_left]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (arcBit_nonneg D x y)
    convert center_probability_lower D hd hΔ x y using 3
    exact congrArg (fun i : DecidableEq V =>
      (@Inter.inter (Finset V) (@Finset.instInter V i) (neighbors D x) (neighbors D y)).card)
      (Subsingleton.elim _ _)
  have hC' : arcCount D / (8*g) ≤ commonCount D / (3*d) := by
    have gp : 0 < 4*g := by positivity
    have dp : 0 < 3*d := by positivity
    have hp : 0 < 8*g := by positivity
    have hCg := (div_le_iff₀ gp).1 hC
    apply (div_le_div_iff₀ hp dp).2
    have h1 : 0 ≤ arcCount D * d := mul_nonneg (arcCount_nonneg D) hd.le
    have h2 : (Fintype.card V : ℝ) * d^2 = 2 * arcCount D * d := by
      nlinarith only [congrArg (fun t : ℝ => t*d) hm]
    rw [h2] at hCg
    nlinarith only [hCg,h1]
  have hs := (hC'.trans hInner).trans hπ
  linarith only [hs,
    show arcCount D * (1 - 1/(8*g)) = arcCount D - arcCount D/(8*g) by ring]

end QuasiKernelBounds.Forward

/- QuasiKernelBounds.ForwardMinimal -/
open scoped BigOperators Finset

namespace QuasiKernelBounds.Forward

open BorelGraphMission

lemma quotient_by_degree (g a n d m : ℝ) (hn : 0 < n)
    (h : d*n = 2*m) : g*n^2/(2*m+a*n) = g*n/(d+a) := by
  rw [← h, ← add_mul]
  have hn' : n ≠ 0 := hn.ne'
  rw [mul_comm (d+a) n, pow_two]
  calc
    g*(n*n)/(n*(d+a)) = (n*(g*n))/(n*(d+a)) := by ring_nf
    _ = _ := mul_div_mul_left (g*n) (d+a) hn'

private lemma card_compl_lt {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    Sᶜ.card < n := by
  have h := Finset.card_pos.mpr hS
  have he := Finset.card_add_card_compl S
  simp only [Fintype.card_fin] at he
  omega

private lemma card_compl_diff {n : ℕ} (S : Finset (Fin n)) :
    (n : ℝ) - (Sᶜ.card : ℝ) = (S.card : ℝ) := by
  have he : S.card + Sᶜ.card = n := by simpa using Finset.card_add_card_compl S
  have he' : (S.card : ℝ) + (Sᶜ.card : ℝ) = n := by exact_mod_cast he
  linarith

private lemma local_residual_bound {n k : ℕ} {g a : ℝ}
    (hSmaller : ∀ i < n, ∀ (j : ℕ) (G : Digraph (Fin i)) (lab : Fin i → Fin j),
      IsOriented G → ProperLabeling G lab →
        g*(i : ℝ)^2/(2*arcCount G+a*i) ≤ meanForwardSet G lab)
    (D : Digraph (Fin n)) (lab : Fin n → Fin k)
    (hD : IsOriented D) (hlab : ProperLabeling D lab)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    g*(Sᶜ.card : ℝ)^2/(2*arcsIn D Sᶜ+a*Sᶜ.card) ≤
      meanForwardSet (D.induce ((Sᶜ : Finset _) : Set _)) (fun x => lab x) := by
  let T : Finset (Fin n) := Sᶜ
  letI hT : Fintype (T : Set (Fin n)) := (inferInstance : Fintype (↑T : Type))
  have he : Fintype.card (T : Set (Fin n)) = T.card := Fintype.card_coe T
  have hc : Fintype.card (T : Set (Fin n)) < n := he.symm ▸ card_compl_lt S hS
  have hh := forward_bound_fin hSmaller (D.induce (T : Set (Fin n))) (fun x => lab x) hc
      (fun _ _ hxy hyx => hD hxy hyx) (fun x y hxy => hlab hxy)
  rwa [he, arcCount_induce] at hh

private noncomputable def deficit {n : ℕ} (D : Digraph (Fin n)) (d : ℝ) (x : Fin n) :=
  max (d - degree D x) 0

private lemma deficit_nonneg {n : ℕ} (D : Digraph (Fin n)) (d : ℝ) (x : Fin n) :
    0 ≤ deficit D d x := le_max_right _ _

private lemma sum_deficit_le {n : ℕ} (D : Digraph (Fin n)) (hD : IsOriented D)
    {d a : ℝ} (ha : 0 ≤ a) (hm : d*(n : ℝ) = 2*arcCount D)
    (hΔ : ∀ x, degree D x ≤ d+a/2) :
    ∑ x : Fin n, deficit D d x ≤ (n : ℝ)*a/2 := by
  have hadd (x : Fin n) :
      deficit D d x = max (degree D x - d) 0 + (d - degree D x) := by
    unfold deficit
    by_cases h : degree D x ≤ d
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), zero_add]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),
        max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
      ring
  simp_rw [hadd, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_degree D hD]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hh : ∑ x : Fin n, max (degree D x - d) 0 ≤ ∑ _x : Fin n, a/2 :=
    Finset.sum_le_sum (fun x _ => max_le (by linarith only [hΔ x]) (by positivity))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  nlinarith only [hm,hh]

/-- A smallest graph violating the boosted estimate has bounded maximum degree
and many common neighbors summed over its arcs. -/
lemma minimum_violation_structure {n k : ℕ} {g a a' : ℝ}
    (hg : 1 ≤ g) (ha : 1 ≤ a) (hshift : 4*a ≤ a') (hshift₂ : 100*(g+1) ≤ a')
    (hOld : HasForwardBound g a)
    (hSmaller : ∀ i < n, ∀ (j : ℕ) (G : Digraph (Fin i)) (lab : Fin i → Fin j),
      IsOriented G → ProperLabeling G lab →
        (g+stepGain)*(i : ℝ)^2/(2*arcCount G+a'*i) ≤ meanForwardSet G lab)
    (D : Digraph (Fin n)) (lab : Fin n → Fin k)
    (hD : IsOriented D) (hlab : ProperLabeling D lab)
    (hB : meanForwardSet D lab < (g+stepGain)*(n : ℝ)^2/(2*arcCount D+a'*n)) :
    ∃ d : ℝ, 0 < n ∧ d * n = 2*arcCount D ∧ 10000*g < d ∧ a' < d ∧ a' < (2*stepGain/g)*d ∧
      (∀ v, degree D v ≤ d+a'/2) ∧ (∀ v, degree D v+1 ≤ 3*d/2) ∧
      n*d^2/(4*g) < commonCount D := by
  classical
  have hN : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    have hm0 : 0 ≤ meanForwardSet D lab := by
      rw [mean_def, ← flatMean_const (Ω := Equiv.Perm (Fin k)) (0 : ℝ)]
      exact flatMean_mono fun _ => Nat.cast_nonneg _
    have hbad : meanForwardSet D lab < 0 := by
      simpa only [hn0, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] using hB
    exact (not_lt_of_ge hm0) hbad
  have hn : (0 : ℝ) < n := by exact_mod_cast hN
  let d := 2*arcCount D/(n : ℝ)
  have hm : d*(n : ℝ) = 2*arcCount D := div_mul_cancel₀ _ hn.ne'
  have hd : 0 ≤ d := div_nonneg (mul_nonneg (by norm_num) (arcCount_nonneg D)) hn.le
  have ha'p : 0 < a' := by linarith
  have hg'p : 0 < g+stepGain := by linarith [stepGain_pos]
  have hb : meanForwardSet D lab < (g+stepGain)*(n : ℝ)/(d+a') := by
    simpa only [quotient_by_degree _ _ _ _ _ hn hm] using hB
  have hold := hOld n k D lab hD hlab
  rw [quotient_by_degree _ _ _ _ _ hn hm] at hold
  have hDense : g/(d+a) < (g+stepGain)/(d+a') := by
    apply (mul_lt_mul_iff_right₀ (a := (n : ℝ)) hn).1
    calc
      (n : ℝ)*(g/(d+a)) = g*n/(d+a) := by ring
      _ < (g+stepGain)*n/(d+a') := hold.trans_lt hb
      _ = (n : ℝ)*((g+stepGain)/(d+a')) := by ring
  have ⟨hs,hdLarge⟩ := violation_dense hg ha hshift hshift₂ hd hDense
  have hdPos : 0 < d := by linarith
  have hgPos : 0 < g := by linarith
  have hs' : a' < d/2 := by
    have hcoeff : 2*stepGain/g ≤ (1/2 : ℝ) := by
      apply (div_le_iff₀ hgPos).2
      norm_num [stepGain]
      linarith
    linarith only [hs, mul_le_mul_of_nonneg_right hcoeff hd]
  have hbpos : 0 < (g+stepGain)/(d+a')^2 := by positivity
  have hT (S : Finset (Fin n)) :
      (g+stepGain)*(n : ℝ)/(d+a') -
          (g+stepGain)*(Sᶜ.card : ℝ)^2/(2*arcsIn D Sᶜ+a'*Sᶜ.card) ≤
        (g+stepGain)/(d+a')^2 *((2*d+a')*(S.card : ℝ) -
            2*(arcCount D-arcsIn D Sᶜ)) := by
    have ht := quotient_tangent (g+stepGain) a' n d Sᶜ.card (arcsIn D Sᶜ)
      hg'p.le ha'p hd (Nat.cast_nonneg _) (arcsIn_nonneg D _)
    rwa [card_compl_diff S, hm,
      show 2*arcCount D - 2*arcsIn D Sᶜ = 2*(arcCount D-arcsIn D Sᶜ) by ring] at ht
  have hΔ (v : Fin n) : degree D v ≤ d+a'/2 := by
    let S : Finset (Fin n) := {v}
    have hR := local_residual_bound hSmaller D lab hD hlab S (Finset.singleton_nonempty v)
    have hf := mean_induce_le D Sᶜ lab
    have hp := sub_pos.mpr (hR.trans_lt (hf.trans_lt hb))
    have ht := hp.trans_le (hT S)
    have ht' := pos_of_mul_pos_right ht hbpos.le
    change 0 < (2*d+a')*((({v} : Finset (Fin n)).card : ℕ) : ℝ) -
      2*(arcCount D-arcsIn D ({v}ᶜ)) at ht'
    rw [arcs_removed_singleton D hD v] at ht'
    simp only [Finset.card_singleton, Nat.cast_one, mul_one] at ht'
    linarith
  have hΔ' (v : Fin n) : degree D v+1 ≤ 3*d/2 := by linarith only [hΔ v, hs', hdLarge, hg]
  have hdev := sum_deficit_le D hD ha'p.le hm hΔ
  have localBound (v : Fin n) :
      (d+a')^2/(g+stepGain) <
      a'*(closedNeighbors D v).card + 2*(∑ x ∈ closedNeighbors D v, deficit D d x) +
        2*arcsIn D (closedNeighbors D v) := by
    let S := closedNeighbors D v
    have hS : S.Nonempty := ⟨v, mem_own_closedNeighbors D v⟩
    have hT' : ∀ x ∈ Sᶜ, x ≠ v ∧ ¬D.Adj v x := by
      intro x hx
      have hn' : x ∉ S := Finset.mem_compl.mp hx
      refine ⟨fun he => hn' (he ▸ mem_own_closedNeighbors D v), fun he => ?_⟩
      exact hn' ((mem_closedNeighbors D v x).2 (Or.inr he))
    have hR := local_residual_bound hSmaller D lab hD hlab S hS
    have hf := mean_induce_add_one_le D v Sᶜ hT' lab
    have hdif : 1 < (g+stepGain)*(n : ℝ)/(d+a') -
          (g+stepGain)*(Sᶜ.card : ℝ)^2/(2*arcsIn D Sᶜ+a'*Sᶜ.card) := by
      linarith only [add_le_add_right hR 1, hf, hb]
    have h := hdif.trans_le (hT S)
    have h' : (d+a')^2/(g+stepGain) <
        (2*d+a')*(S.card : ℝ) - 2*(arcCount D-arcsIn D Sᶜ) := by
      have h'' : 1 < ((2*d+a')*(S.card : ℝ) - 2*(arcCount D-arcsIn D Sᶜ)) *
          ((g+stepGain)/(d+a')^2) := by rw [mul_comm]; exact h
      have hh := (div_lt_iff₀ hbpos).2 h''
      simpa only [one_div_div] using hh
    rw [arcs_removed D hD] at h'
    have hsum : (d*(S.card : ℝ)) - (∑ x ∈ S, degree D x) ≤ ∑ x ∈ S, deficit D d x := by
      have hs : ∑ x ∈ S, (d-degree D x) ≤ ∑ x ∈ S, deficit D d x :=
        Finset.sum_le_sum (fun x _ => le_max_left _ _)
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
      nlinarith only [hs]
    change (d+a')^2/(g+stepGain) < a'*(S.card : ℝ) +
      2*(∑ x ∈ S, deficit D d x) + 2*arcsIn D S
    linarith only [h',hsum,
      show (2*d+a')*(S.card : ℝ) = 2*(d*(S.card : ℝ)) + a'*(S.card : ℝ) by ring]
  have hcardSum : (∑ v : Fin n, ((closedNeighbors D v).card : ℝ)) = n*(d+1) := by
    simp_rw [card_closedNeighbors, Finset.sum_add_distrib, sum_degree D hD]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    nlinarith only [hm]
  have hdevSum :
      (∑ v : Fin n, ∑ x ∈ closedNeighbors D v, deficit D d x) ≤ (d+a'/2+1)*(n*a'/2) := by
    rw [sum_closedNeighbors D]
    calc
      _ ≤ ∑ x : Fin n, (d+a'/2+1)*deficit D d x := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (deficit_nonneg D d x)
        linarith only [hΔ x]
      _ = (d+a'/2+1)*(∑ x : Fin n, deficit D d x) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hdev (by positivity)
  have hglob := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun v _ => localBound v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hcardSum, sum_arcsIn_closedNeighbors D] at hglob
  have hin := mul_le_mul_of_nonneg_left hdevSum (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨d,hN,hm,hdLarge,by linarith,hs,hΔ,hΔ',?_⟩
  apply common_lower_of_tangent hn hg hdLarge ha'p.le hs
  rw [← hm, ← mul_div_assoc] at hglob
  nlinarith only [hglob,hin]

end QuasiKernelBounds.Forward

/- QuasiKernelBounds.SamplerInterface -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

/-- A draw before the independent order of the label blocks is sampled. The
unused block identifiers have no effect on the order of the original labels. -/
structure SamplerData {n k c : ℕ} (D : Digraph (Fin n)) (classOf : Fin n → Fin c)
    (label : Fin n → Fin k) (q eta xi : ℝ) where
  Outcome : Type
  finiteOutcome : Fintype Outcome
  law : @FiniteLaw Outcome finiteOutcome
  block : Outcome → Fin k → Fin k
  fine : Outcome → Equiv.Perm (Fin k)
  selected : Outcome → Finset (Fin n)
  merged : Outcome → Equiv.Perm (Fin k) → Equiv.Perm (Fin k)
  merged_lt_iff : ∀ ω coarse a b,
    merged ω coarse a < merged ω coarse b ↔
      coarse (block ω a) < coarse (block ω b) ∨
        (block ω a = block ω b ∧ fine ω a < fine ω b)
  within : ∀ ω, 0 < law.mass ω → ∀ x ∈ selected ω, ∀ y ∈ selected ω,
    classOf x = classOf y → D.Arc x y →
      block ω (label x) = block ω (label y) ∧ fine ω (label x) < fine ω (label y)
  marginal : ∀ x, law.prob (fun ω => x ∈ selected ω) = q
  pair : ∀ x y, classOf x ≠ classOf y → label x ≠ label y →
    law.prob (fun ω => x ∈ selected ω ∧ y ∈ selected ω) ≤ (1 + eta) * q^2
  pair_same_block : ∀ x y, classOf x ≠ classOf y → label x ≠ label y →
    law.prob (fun ω => x ∈ selected ω ∧ y ∈ selected ω ∧ block ω (label x) = block ω (label y))
      ≤ xi * q^2
  uniform_merged : ∀ f : Equiv.Perm (Fin k) → ℝ,
    law.mean (fun ω => FiniteLaw.uniform.mean (fun coarse => f (merged ω coarse))) =
      FiniteLaw.uniform.mean f

/-- The finite-law version of the disjoint-class sampler used in the
forward-set estimate. -/
def HasDisjointClassSampler : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n k c Dmax : ℕ) (D : Digraph (Fin n)) (classOf : Fin n → Fin c)
      (label : Fin n → Fin k) (T eta xi : ℝ),
      IsOriented D →
      (∀ i, Fintype.card {v // classOf v = i} ≤ Dmax) →
      (∀ x y, classOf x = classOf y → D.Arc x y → label x ≠ label y) →
      1 ≤ T → 0 < eta → eta ≤ 1 → 0 < xi → xi ≤ 1 →
      Real.exp (C * (1 + T + eta⁻¹ + xi⁻¹)^2) ≤ (Dmax : ℝ) →
      Nonempty (SamplerData D classOf label (T / Dmax) eta xi)

end QuasiKernelBounds

/- QuasiKernelBounds.ForwardSample -/
open scoped BigOperators Finset

namespace QuasiKernelBounds.Forward

open BorelGraphMission

section Counts

variable {V : Type*} [Fintype V]

private noncomputable def edgeSet (D : Digraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => D.Arc e.1 e.2

private lemma mem_edgeSet (D : Digraph V) (e : V × V) :
    e ∈ edgeSet D ↔ D.Arc e.1 e.2 := by
  classical
  simp [edgeSet]

private noncomputable def edgesOn [DecidableEq V] (D : Digraph V) (S : Finset V) :
    Finset (V × V) :=
  (edgeSet D).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)

private lemma arcsIn_edgeSet [DecidableEq V] (D : Digraph V) (S : Finset V) :
    arcsIn D S = ((edgesOn D S).card : ℝ) := by
  classical
  unfold arcsIn arcsBetween edgesOn
  rw [← Finset.sum_product (f := fun (e : V × V) => arcBit D e.1 e.2)]
  rw [Finset.natCast_card_filter]
  calc
    _ = ∑ e ∈ Finset.univ, if e ∈ S ×ˢ S then arcBit D e.1 e.2 else 0 :=
      by
        rw [← Finset.sum_filter]
        have he : Finset.univ.filter (fun e => e ∈ S ×ˢ S) = S ×ˢ S := by
          ext e
          simp
        rw [he]
    _ = _ := by
      rw [edgeSet, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases harc : D.Arc e.1 e.2 <;>
        by_cases hs : e.1 ∈ S ∧ e.2 ∈ S <;>
        simp [arcBit, Finset.mem_product, harc, hs]

private lemma arcCount_edgeSet (D : Digraph V) :
    arcCount D = ((edgeSet D).card : ℝ) := by
  classical
  rw [arcCount, arcsIn_edgeSet]
  simp [edgesOn]

private lemma edgeSet_mono (G D : Digraph V) (h : ∀ x y, G.Arc x y → D.Arc x y) :
    edgeSet G ⊆ edgeSet D := by
  intro e he
  exact (mem_edgeSet D e).2 (h _ _ ((mem_edgeSet G e).1 he))

private lemma mean_card_filter {Ω : Type*} [Fintype Ω] (law : FiniteLaw Ω)
    (S : Finset V) (p : Ω → V → Prop) [∀ ω x, Decidable (p ω x)] :
    law.mean (fun ω => ((S.filter (p ω)).card : ℝ)) = ∑ x ∈ S, law.prob (fun ω => p ω x) := by
  classical
  simp_rw [Finset.natCast_card_filter]
  rw [law.mean_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact law.mean_congr (fun ω _ => by by_cases he : p ω x <;> simp [FiniteLaw.prob, he])

end Counts

section Sample

variable {n k c : ℕ} {D : Digraph (Fin n)} {classOf : Fin n → Fin c}
  {lab : Fin n → Fin k} {q eta xi : ℝ}
  (A : SamplerData D classOf lab q eta xi)

private abbrev cross : Digraph (Fin n) := crossGraph D classOf

private noncomputable def badEdges (ω : A.Outcome) : Finset (Fin n × Fin n) := by
  classical
  exact (edgeSet (cross (D := D) (classOf := classOf))).filter fun e =>
    e.1 ∈ A.selected ω ∧ e.2 ∈ A.selected ω ∧ A.block ω (lab e.1) = A.block ω (lab e.2)

private noncomputable def badVertices (ω : A.Outcome) : Finset (Fin n) :=
  (badEdges A ω).image Prod.fst ∪ (badEdges A ω).image Prod.snd

private noncomputable def remaining (ω : A.Outcome) : Finset (Fin n) :=
  A.selected ω \ badVertices A ω

private lemma remaining_subset (ω : A.Outcome) : remaining A ω ⊆ A.selected ω :=
  Finset.sdiff_subset

private lemma card_badVertices_le (ω : A.Outcome) :
    (badVertices A ω).card ≤ 2*(badEdges A ω).card := by
  unfold badVertices
  have h := Finset.card_union_le ((badEdges A ω).image Prod.fst) ((badEdges A ω).image Prod.snd)
  have h₁ := Finset.card_image_le (s := badEdges A ω) (f := Prod.fst)
  have h₂ := Finset.card_image_le (s := badEdges A ω) (f := Prod.snd)
  omega

private lemma remaining_label_proper (ω : A.Outcome) :
    ProperLabeling ((cross (D := D) (classOf := classOf)).induce (remaining A ω : Set (Fin n)))
      (fun x => A.block ω (lab x)) := by
  intro x y hxy hblock
  have he : (x.val,y.val) ∈ badEdges A ω := by
    apply Finset.mem_filter.mpr
    exact ⟨(mem_edgeSet _ _).2 hxy,
      remaining_subset A ω x.property, remaining_subset A ω y.property, hblock⟩
  have hx : x.val ∈ badVertices A ω := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨(x.val,y.val),he,rfl⟩)
  exact (Finset.mem_sdiff.mp x.property).2 hx

private lemma expected_selected_card :
    letI := A.finiteOutcome
    A.law.mean (fun ω => ((A.selected ω).card : ℝ)) = q*(n : ℝ) := by
  classical
  letI := A.finiteOutcome
  have hs (ω : A.Outcome) : A.selected ω = Finset.univ.filter (fun x => x ∈ A.selected ω) := by
    ext x
    simp
  calc
    _ = A.law.mean (fun ω => (((Finset.univ : Finset (Fin n)).filter
        (fun x => x ∈ A.selected ω)).card : ℝ)) := A.law.mean_congr (fun ω _ => by rw [← hs ω])
    _ = _ := by
      rw [mean_card_filter]
      simp only [A.marginal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private lemma expected_selected_edges (hlab : ProperLabeling D lab) :
    letI := A.finiteOutcome
    A.law.mean (fun ω => arcsIn (cross (D := D) (classOf := classOf)) (A.selected ω)) ≤
      (1+eta)*q^2*arcCount (cross (D := D) (classOf := classOf)) := by
  classical
  letI := A.finiteOutcome
  simp_rw [arcsIn_edgeSet, edgesOn]
  rw [mean_card_filter, arcCount_edgeSet]
  calc
    _ ≤ ∑ _e ∈ edgeSet (cross (D := D) (classOf := classOf)), (1+eta)*q^2 := by
      refine Finset.sum_le_sum fun e he => ?_
      have hh := (mem_edgeSet (cross (D := D) (classOf := classOf)) e).1 he
      exact A.pair _ _ hh.2 (hlab hh.1)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

private lemma expected_bad_edges (hlab : ProperLabeling D lab) (hxi : 0 ≤ xi) :
    letI := A.finiteOutcome
    A.law.mean (fun ω => ((badEdges A ω).card : ℝ)) ≤ xi*q^2*arcCount D := by
  classical
  letI := A.finiteOutcome
  unfold badEdges
  rw [mean_card_filter, arcCount_edgeSet]
  calc
    _ ≤ ∑ _e ∈ edgeSet (cross (D := D) (classOf := classOf)), xi*q^2 := by
      refine Finset.sum_le_sum fun e he => ?_
      have hh := (mem_edgeSet (cross (D := D) (classOf := classOf)) e).1 he
      exact A.pair_same_block _ _ hh.2 (hlab hh.1)
    _ = ((edgeSet (cross (D := D) (classOf := classOf))).card : ℝ)*(xi*q^2) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Finset.card_le_card (edgeSet_mono (cross (D := D) (classOf := classOf)) D
        (fun _ _ h => h.1))

private lemma expected_remaining_card (hlab : ProperLabeling D lab) (hxi : 0 ≤ xi) :
    letI := A.finiteOutcome
    q*n - 2*(xi*q^2*arcCount D) ≤ A.law.mean (fun ω => ((remaining A ω).card : ℝ)) ∧
      A.law.mean (fun ω => ((remaining A ω).card : ℝ)) ≤ q*n := by
  classical
  letI := A.finiteOutcome
  constructor
  · have hcard (ω : A.Outcome) :
        ((A.selected ω).card : ℝ) - 2*((badEdges A ω).card : ℝ) ≤ (remaining A ω).card := by
      have hc := Finset.card_sdiff_add_card_inter (A.selected ω) (badVertices A ω)
      have hi := Finset.card_le_card (Finset.inter_subset_right : A.selected ω ∩ badVertices A ω ⊆ _)
      have hnat := card_badVertices_le A ω
      have hh : (A.selected ω).card ≤ (remaining A ω).card + 2*(badEdges A ω).card := by
        unfold remaining
        omega
      have hh' : ((A.selected ω).card : ℝ) ≤ (remaining A ω).card + 2*(badEdges A ω).card := by
        exact_mod_cast hh
      linarith
    have h := A.law.mean_mono hcard
    rw [A.law.mean_sub, A.law.mean_mul_left, expected_selected_card A] at h
    have h' := expected_bad_edges A hlab hxi
    linarith only [h,h']
  · rw [← expected_selected_card A]
    exact A.law.mean_mono (fun ω => by exact_mod_cast Finset.card_le_card (remaining_subset A ω))

private lemma expected_remaining_edges (hlab : ProperLabeling D lab) :
    letI := A.finiteOutcome
    A.law.mean (fun ω => arcsIn (cross (D := D) (classOf := classOf)) (remaining A ω)) ≤
      (1+eta)*q^2*arcCount (cross (D := D) (classOf := classOf)) := by
  letI := A.finiteOutcome
  refine (A.law.mean_mono ?_).trans (expected_selected_edges A hlab)
  intro ω
  simp_rw [arcsIn_edgeSet, edgesOn]
  exact_mod_cast Finset.card_le_card (show
    ((edgeSet (cross (D := D) (classOf := classOf))).filter
      (fun e => e.1 ∈ remaining A ω ∧ e.2 ∈ remaining A ω)) ⊆
    ((edgeSet (cross (D := D) (classOf := classOf))).filter
      (fun e => e.1 ∈ A.selected ω ∧ e.2 ∈ A.selected ω)) from by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨h1,h2,h3⟩
    exact Finset.mem_filter.mpr ⟨h1,remaining_subset A ω h2,remaining_subset A ω h3⟩)

private lemma sampled_forward_max_le (ω : A.Outcome) (hω : 0 < @FiniteLaw.mass A.Outcome A.finiteOutcome A.law ω)
    (π : Equiv.Perm (Fin k)) :
    forwardMaximum ((cross (D := D) (classOf := classOf)).induce (remaining A ω : Set (Fin n)))
      (fun x => A.block ω (lab x)) π ≤ forwardMaximum D lab (A.merged ω π) := by
  apply forwardMaximum_map ⟨Subtype.val, Subtype.val_injective⟩
  intro S hS x y hx hy hxy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
  apply (A.merged_lt_iff ω π _ _).2
  by_cases he : classOf x'.val = classOf y'.val
  · exact Or.inr (A.within ω hω _ (remaining_subset A ω x'.property) _
      (remaining_subset A ω y'.property) he hxy)
  · exact Or.inl (hS hx' hy' ⟨hxy, he⟩)

include A in
/-- Convert a sample with controlled cross-class pairs into a lower bound
on the unconditional expectation of the original forward maximum. -/
lemma sampler_forward_mean_bound {g a : ℝ} (hOld : HasForwardBound g a)
    (hg : 0 ≤ g) (ha : 0 < a) (hD : IsOriented D) (hlab : ProperLabeling D lab)
    (hxi : 0 ≤ xi) :
    ∃ j r : ℝ, q*n - 2*(xi*q^2*arcCount D) ≤ j ∧ j ≤ q*n ∧
      0 ≤ r ∧ r ≤ (1+eta)*q^2*arcCount (crossGraph D classOf) ∧
      g*j^2/(2*r+a*j) ≤ meanForwardSet D lab := by
  classical
  letI := A.finiteOutcome
  let R := crossGraph D classOf
  let x : A.Outcome → ℝ := fun ω => (remaining A ω).card
  let m : A.Outcome → ℝ := fun ω => arcsIn R (remaining A ω)
  let z : A.Outcome → ℝ := fun ω => 2*m ω + a*x ω
  let j := A.law.mean x
  let r := A.law.mean m
  have hx0 (ω : A.Outcome) : 0 ≤ x ω := Nat.cast_nonneg _
  have hm0 (ω : A.Outcome) : 0 ≤ m ω := arcsIn_nonneg R _
  have hz0 (ω : A.Outcome) : 0 ≤ z ω := by
    dsimp [z]
    exact add_nonneg (mul_nonneg (by norm_num) (hm0 ω)) (mul_nonneg ha.le (hx0 ω))
  have hzero (ω : A.Outcome) (hz : z ω = 0) : x ω = 0 := by
    have hz' : 2*m ω+a*x ω = 0 := hz
    by_contra! hne
    have hpx := mul_pos ha (lt_of_le_of_ne (hx0 ω) (Ne.symm hne))
    linarith only [hz',hpx,hm0 ω]
  have hzMean : A.law.mean z = 2*r+a*j := by
    dsimp [z,r,j]
    rw [A.law.mean_add, A.law.mean_mul_left, A.law.mean_mul_left]
  have hJensen := A.law.mean_sq_div x z hz0 hzero
  rw [hzMean] at hJensen
  obtain ⟨hJlo,hJhi⟩ := expected_remaining_card A hlab hxi
  refine ⟨j,r,hJlo,hJhi,A.law.mean_nonneg hm0,expected_remaining_edges A hlab,?_⟩
  have hpoint (ω : A.Outcome) (hω : 0 < @FiniteLaw.mass A.Outcome A.finiteOutcome A.law ω) :
      g*(x ω)^2/z ω ≤ (FiniteLaw.uniform : FiniteLaw (Equiv.Perm (Fin k))).mean
        (fun π => (forwardMaximum D lab (A.merged ω π) : ℝ)) := by
    let T : Finset (Fin n) := remaining A ω
    let G := R.induce (T : Set (Fin n))
    letI hT : Fintype (T : Set (Fin n)) := (inferInstance : Fintype (↑T : Type))
    let bl : (↑T : Type) → Fin k := fun y => A.block ω (lab y)
    have hRo := crossGraph_oriented D hD classOf
    have hGo : IsOriented G := fun _ _ hxy hyx => hRo hxy hyx
    have hi : g*(x ω)^2/z ω ≤ meanForwardSet G bl := by
      have he : Fintype.card (T : Set (Fin n)) = T.card := Fintype.card_coe T
      have hh := forward_bound_fintype hOld G bl hGo (remaining_label_proper A ω)
      rw [he] at hh
      simpa only [arcCount_induce, z, m, x, R, T, G, bl] using hh
    refine hi.trans ?_
    rw [FiniteLaw.uniform_mean, mean_def]
    exact flatMean_mono (fun π => by exact_mod_cast sampled_forward_max_le A ω hω π)
  have hw := A.law.mean_le_on_support hpoint
  rw [A.uniform_merged (fun π => (forwardMaximum D lab π : ℝ)), FiniteLaw.uniform_mean] at hw
  change (A.law.mean (fun ω => g*x ω^2/z ω)) ≤ meanForwardSet D lab at hw
  simp_rw [mul_div_assoc, A.law.mean_mul_left] at hw
  calc
    _ = g*(j^2/(2*r+a*j)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hJensen hg).trans hw

end Sample

end QuasiKernelBounds.Forward

/- QuasiKernelBounds.IterLog -/
set_option autoImplicit false

namespace QuasiKernelBounds

open Filter

theorem powTower_pos (k : ℕ) : 0 < powTower k := by
  cases k with
  | zero => decide
  | succ k => exact pow_pos (by decide : 0 < (2 : ℕ)) _

theorem powTower_strictMono : StrictMono powTower := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact Nat.lt_two_pow_self

theorem powTower_ge_index (k : ℕ) : k + 1 ≤ powTower k := by
  induction k with
  | zero => decide
  | succ k ih =>
    exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt (powTower_strictMono (Nat.lt_succ_self k)))

/-- The tower thresholds are exact, including at their endpoints. -/
theorem iterLogFactor_threshold (x : ℝ) (k : ℕ) :
    iterLogFactor x ≤ k + 1 ↔ x ≤ (powTower k : ℝ) := by
  unfold iterLogFactor
  rw [Nat.add_comm 1, Nat.add_le_add_iff_right, Nat.find_le_iff]
  constructor
  · rintro ⟨j,hj,h⟩
    have he : max 1 x ≤ (powTower j : ℝ) := Nat.ceil_le.mp h
    exact (le_max_right (1 : ℝ) x).trans (he.trans (by
      exact_mod_cast powTower_strictMono.monotone hj))
  · intro hx
    refine ⟨k,le_rfl,Nat.ceil_le.mpr (max_le ?_ hx)⟩
    exact_mod_cast powTower_pos k

theorem iterLogFactor_pos (x : ℝ) : 0 < iterLogFactor x := by
  unfold iterLogFactor
  omega

theorem iterLogFactor_le_of_le_tower {x : ℝ} {k : ℕ} (h : x ≤ (powTower k : ℝ)) :
    iterLogFactor x ≤ k + 1 := (iterLogFactor_threshold _ _).mpr h

theorem le_tower_of_iterLogFactor_le {x : ℝ} {k : ℕ} (h : iterLogFactor x ≤ k + 1) :
    x ≤ (powTower k : ℝ) := (iterLogFactor_threshold _ _).mp h

theorem iterLogFactor_mono : Monotone iterLogFactor := by
  intro x y hxy
  let k := iterLogFactor y - 1
  have hk : k + 1 = iterLogFactor y := by have hy := iterLogFactor_pos y; dsimp [k]; omega
  rw [← hk]
  exact iterLogFactor_le_of_le_tower (hxy.trans (le_tower_of_iterLogFactor_le (le_of_eq hk.symm)))

theorem iterLogFactor_le_ceil_succ (x : ℝ) : iterLogFactor x ≤ ⌈x⌉₊ + 1 :=
  iterLogFactor_le_of_le_tower ((Nat.le_ceil x).trans (by
    exact_mod_cast (Nat.le_succ ⌈x⌉₊).trans (powTower_ge_index _)))

theorem iterLogFactor_tendsto_atTop : Tendsto iterLogFactor atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop ((powTower n : ℝ) + 1)] with x hx
  by_contra! hn
  have ht := le_tower_of_iterLogFactor_le (k := n) (by omega : iterLogFactor x ≤ n + 1)
  linarith

private theorem sq_le_two_pow_of_four_le (m : ℕ) (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ (2 : ℕ) m]
    have hmInt : (4 : ℤ) ≤ m := by exact_mod_cast hm
    have hm' : ((m + 1)^2 : ℕ) ≤ 2 * m^2 := by
      exact_mod_cast (show ((m : ℤ) + 1)^2 ≤ 2*(m : ℤ)^2 by
        nlinarith [sq_nonneg ((m : ℤ)-4)])
    exact hm'.trans (by omega)

theorem powTower_sq_le_next (k : ℕ) : powTower k ^ 2 ≤ powTower (k + 1) := by
  rcases k with _ | (_ | k)
  · decide
  · decide
  · have h : 4 ≤ powTower (k + 2) := by
      change powTower 2 ≤ powTower (k+2)
      exact powTower_strictMono.monotone (by omega)
    exact sq_le_two_pow_of_four_le _ h

theorem iterLogFactor_le_succ_of_le_pow {x y : ℝ} (hx : 1 ≤ x) (hy : y ≤ x ^ 2) :
    iterLogFactor y ≤ iterLogFactor x + 1 := by
  let k := iterLogFactor x - 1
  have hpos := iterLogFactor_pos x
  have hk : k + 1 = iterLogFactor x := by dsimp [k]; omega
  have ht := le_tower_of_iterLogFactor_le (le_of_eq hk.symm)
  have hbound : y ≤ (powTower (k+1) : ℝ) :=
    hy.trans ((pow_le_pow_left₀ (zero_le_one.trans hx) ht 2).trans (by
      exact_mod_cast powTower_sq_le_next k))
  simpa only [hk] using iterLogFactor_le_of_le_tower hbound

/-- A fixed scale factor and a square cause at most a fixed number of extra iterations. -/
theorem iterLogFactor_le_add_of_le_smul_sq {a x y : ℝ} (ha : 1 ≤ a) (hx : 1 ≤ x)
    (hy : y ≤ a * x ^ 2) :
    iterLogFactor y ≤ iterLogFactor x + iterLogFactor a + 2 := by
  let b := max a x
  have hb : 1 ≤ b := ha.trans (le_max_left _ _)
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hbound : y ≤ (b^2)^2 := by
    calc
      y ≤ a * x^2 := hy
      _ ≤ b * b^2 := mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hx' (le_max_right _ _) 2)
        (sq_nonneg x) hb'
      _ ≤ (b^2)^2 := by
        have h : b*b^2 ≤ b^2*b^2 := mul_le_mul_of_nonneg_right
          (by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hb hb') (sq_nonneg b)
        simpa only [pow_two] using h
  have h1 := iterLogFactor_le_succ_of_le_pow (x := b^2) (show 1 ≤ b^2 by
    exact one_le_pow₀ hb) hbound
  have h2 := iterLogFactor_le_succ_of_le_pow hb (y := b^2) le_rfl
  have h3 : iterLogFactor b ≤ iterLogFactor x + iterLogFactor a := by
    rcases le_total a x with h | h <;> simp [b, max_eq_right h, max_eq_left h]
  omega

end QuasiKernelBounds

/- QuasiKernelBounds.ForwardTheorem -/
open scoped BigOperators Finset

namespace QuasiKernelBounds.Forward

open BorelGraphMission

private noncomputable def sampleSize (g a : ℝ) : ℝ := 100000*g*(a+1)

private noncomputable def pairSlack (g a : ℝ) : ℝ := sampleSlack g/(2*sampleSize g a)

private noncomputable def samplerThreshold (C g a : ℝ) : ℝ :=
  Real.exp (C*(1+sampleSize g a+(sampleSlack g)⁻¹+(pairSlack g a)⁻¹)^2)

private def CanSample (C : ℝ) : Prop :=
  ∀ (n k c Dmax : ℕ) (D : Digraph (Fin n)) (classOf : Fin n → Fin c)
      (lab : Fin n → Fin k) (T eta xi : ℝ),
    IsOriented D →
    (∀ i, Fintype.card {v // classOf v = i} ≤ Dmax) →
    (∀ x y, classOf x = classOf y → D.Arc x y → lab x ≠ lab y) →
    1 ≤ T → 0 < eta → eta ≤ 1 → 0 < xi → xi ≤ 1 →
    Real.exp (C*(1+T+eta⁻¹+xi⁻¹)^2) ≤ (Dmax : ℝ) →
    Nonempty (SamplerData D classOf lab (T/Dmax) eta xi)

private lemma sampleSize_large {g a : ℝ} (hg : 1 ≤ g) (ha : 1 ≤ a) :
    1 ≤ sampleSize g a := by
  have h := mul_le_mul hg (show 1 ≤ a+1 by linarith) (by norm_num) (by linarith)
  dsimp [sampleSize]
  nlinarith only [h]

private lemma sampleSlack_pos {g : ℝ} (hg : 0 < g) : 0 < sampleSlack g := by
  dsimp [sampleSlack]
  positivity

private lemma sampleSlack_le_one {g : ℝ} (hg : 1 ≤ g) : sampleSlack g ≤ 1 := by
  unfold sampleSlack
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < 1000*g)).2
  linarith

private lemma pairSlack_pos {g a : ℝ} (hg : 1 ≤ g) (ha : 1 ≤ a) :
    0 < pairSlack g a := by
  have hB : 0 < sampleSize g a := by linarith [sampleSize_large hg ha]
  exact div_pos (sampleSlack_pos (by linarith)) (by positivity)

private lemma pairSlack_le_one {g a : ℝ} (hg : 1 ≤ g) (ha : 1 ≤ a) :
    pairSlack g a ≤ 1 := by
  have hB := sampleSize_large hg ha
  unfold pairSlack
  apply (div_le_iff₀ (by linarith : 0 < 2*sampleSize g a)).2
  linarith only [sampleSlack_le_one hg,hB]

private lemma bound_step {C g a a' : ℝ} (hSampler : CanSample C)
    (hg : 1 ≤ g) (ha : 1 ≤ a) (ha'₁ : 4*a ≤ a') (ha'₂ : 100*(g+1) ≤ a')
    (ha'₃ : samplerThreshold C g a ≤ a') (hOld : HasForwardBound g a) :
    HasForwardBound (g+stepGain) a' := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k D lab hD hlab
    by_contra! hB
    obtain ⟨d,hn,hm,hd,has,_,hΔ,hΔ',hcommon⟩ :=
      minimum_violation_structure hg ha ha'₁ ha'₂ hOld ih D lab hD hlab hB
    have hd0 : 0 < d := by linarith
    have hg0 : 0 < g := by linarith
    have ha'0 : 0 < a' := by linarith
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
    obtain ⟨π,hcross⟩ := exists_center_partition D hg0 hd0 hΔ'
      (by simpa only [Fintype.card_fin] using hm)
      (by simpa only [Fintype.card_fin] using hcommon.le)
    let F := center D π
    let R := crossGraph D F
    let U := d+a'/2+1
    let Dmax := ⌈U⌉₊
    let B := sampleSize g a
    let s := sampleSlack g
    let xi := pairSlack g a
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have hceil : U ≤ (Dmax : ℝ) := Nat.le_ceil _
    have hceil' : (Dmax : ℝ) < U+1 := Nat.ceil_lt_add_one hU
    have hupper : (Dmax : ℝ) ≤ 2*d := by dsimp [U] at hceil'; linarith
    have hlower : d ≤ (Dmax : ℝ) := by dsimp [U] at hceil; linarith
    have hDmax : 0 < (Dmax : ℝ) := hd0.trans_le hlower
    have hsize (v : Fin n) : Fintype.card {x // F x = v} ≤ Dmax := by
      apply (card_center_class_le D π v).trans
      have hcv := card_closedNeighbors D v
      have hbound : ((closedNeighbors D v).card : ℝ) ≤ Dmax := by
        dsimp [U] at hceil
        linarith only [hcv,hΔ v,hceil]
      exact_mod_cast hbound
    have hth : Real.exp (C*(1+B+s⁻¹+xi⁻¹)^2) ≤ (Dmax : ℝ) :=
      ha'₃.trans (has.le.trans hlower)
    let q := B/(Dmax : ℝ)
    have hB1 : 1 ≤ B := sampleSize_large hg ha
    have hBp : 0 < B := by linarith
    have hq : 0 < q := div_pos hBp hDmax
    have hqlo : B/2 ≤ q*d := by
      dsimp [q]
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hDmax).2
      nlinarith only [mul_le_mul_of_nonneg_left hupper hBp.le]
    have hqhi : q*d ≤ B := by
      dsimp [q]
      rw [div_mul_eq_mul_div, div_le_iff₀ hDmax]
      exact mul_le_mul_of_nonneg_left hlower hBp.le
    have hs0 : 0 < s := sampleSlack_pos hg0
    have hxi0 : 0 < xi := pairSlack_pos hg ha
    obtain ⟨S⟩ := hSampler n k n Dmax D F lab B s xi hD hsize
      (fun _ _ _ harc => hlab harc) hB1 hs0 (sampleSlack_le_one hg) hxi0
      (pairSlack_le_one hg ha) hth
    obtain ⟨j,r,hJlo,hJhi,hr0,hR,hmean⟩ := sampler_forward_mean_bound S hOld hg0.le
      (by linarith) hD hlab hxi0.le
    have hJlo' : (1-s)*(q*n) ≤ j := by
      have hxi : xi*B = s/2 := by
        change s/(2*B)*B = s/2
        field_simp
      have hmul := mul_le_mul_of_nonneg_left hqhi hxi0.le
      rw [hxi] at hmul
      have hprod := mul_le_mul_of_nonneg_right hmul (show 0 ≤ q*(n : ℝ) by positivity)
      have hident : 2*(xi*q^2*arcCount D) = (xi*(q*d))*(q*(n : ℝ)) := by
        calc
          _ = (xi*q^2)*(2*arcCount D) := by ring
          _ = _ := by rw [← hm]; ring
      rw [hident] at hJlo
      nlinarith only [hprod,hJlo,hs0,show 0 ≤ s*(q*(n : ℝ)) by positivity]
    have hr : 2*r ≤ (q*n)*(q*d)*(1+s)*(1-1/(8*g)) := by
      have hM := mul_le_mul_of_nonneg_left hcross
        (show 0 ≤ (1+s)*q^2 by positivity)
      have hR' := mul_le_mul_of_nonneg_left (hR.trans hM) (by norm_num : (0 : ℝ) ≤ 2)
      have heq : 2*((1+s)*q^2*(arcCount D*(1-1/(8*g)))) =
          (q*n)*(q*d)*(1+s)*(1-1/(8*g)) := by
        calc
          _ = (2*arcCount D)*((1+s)*q^2*(1-1/(8*g))) := by ring
          _ = _ := by rw [← hm]; ring
      rwa [heq] at hR'
    have hnew := (sampled_ratio_lower hn0 hd0 hg ha hq (le_refl B) hqlo
      hJlo' hJhi hr0 hr).trans hmean
    rw [quotient_by_degree _ _ _ _ _ hn0 hm] at hB
    have hle : (g+stepGain)*(n : ℝ)/(d+a') ≤ (g+1/10)*(n : ℝ)/d := by
      calc
        _ ≤ (g+1/10)*(n : ℝ)/(d+a') := by
          apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right _ hn0.le) (by positivity)
          norm_num [stepGain]
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hd0 (by linarith)
    exact (not_lt_of_ge (hle.trans hnew) hB)


private lemma bound_mono_shift {a b g : ℝ} (ha : 0 < a) (hab : a ≤ b) (hg : 0 ≤ g)
    (h : HasForwardBound g a) : HasForwardBound g b := by
  intro n k D lab hD hlab
  by_cases hn : n = 0
  · simpa only [hn, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] using
      h n k D lab hD hlab
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hm : 0 ≤ arcCount D := arcCount_nonneg D
    have hdenom : 0 < 2*arcCount D+a*n := by positivity
    have hstep : 2*arcCount D+a*n ≤ 2*arcCount D+b*n :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hab hn0.le)
    exact (div_le_div_of_nonneg_left (by positivity) hdenom hstep).trans (h n k D lab hD hlab)

private lemma tower_cast_mono : Monotone (fun i => (powTower i : ℝ)) :=
  fun i j h => by
    change (powTower i : ℝ) ≤ (powTower j : ℝ)
    exact_mod_cast powTower_strictMono.monotone h

private lemma tower_cast_ge (i : ℕ) : (i : ℝ)+1 ≤ (powTower i : ℝ) := by
  exact_mod_cast powTower_ge_index i

private lemma tower_cast_square (i : ℕ) : (powTower i : ℝ)^2 ≤ (powTower (i+1) : ℝ) := by
  exact_mod_cast powTower_sq_le_next i

private lemma tower_step_power (i : ℕ) : (powTower i : ℝ)^8 ≤ (powTower (i+3) : ℝ) := by
  calc
    _ = (((powTower i : ℝ)^2)^2)^2 := by ring
    _ ≤ (((powTower (i+1) : ℝ))^2)^2 := by gcongr; exact tower_cast_square i
    _ ≤ ((powTower (i+2) : ℝ))^2 := by
      gcongr
      exact tower_cast_square (i+1)
    _ ≤ _ := tower_cast_square (i+2)

private lemma threshold_poly {C g a : ℝ} (hC : 0 < C) (hg : 1 ≤ g) (hga : g ≤ a) :
    samplerThreshold C g a ≤ Real.exp (C*10^18*a^6) := by
  have ha : 1 ≤ a := hg.trans hga
  have hg0 : 0 < g := by linarith
  have ha0 : 0 < a := by linarith
  have hs : (sampleSlack g)⁻¹ = 1000*g := by
    rw [sampleSlack, one_div, inv_inv]
  have hxi : (pairSlack g a)⁻¹ = 2*sampleSize g a*(1000*g) := by
    rw [pairSlack, inv_div, div_eq_mul_inv, hs]
  have hB : sampleSize g a ≤ 200000*a^2 := by
    unfold sampleSize
    have hb := mul_le_mul hga (show a+1 ≤ 2*a by linarith) (show 0 ≤ a+1 by positivity) ha0.le
    nlinarith only [hb]
  have hxiBound : 2*sampleSize g a*(1000*g) ≤ 400000000*a^3 := by
    have hBm := mul_le_mul hB (show 1000*g ≤ 1000*a by linarith)
      (show 0 ≤ 1000*g by positivity) (show 0 ≤ 200000*a^2 by positivity)
    nlinarith only [hBm]
  have ha2 : a ≤ a^2 := by nlinarith only [mul_nonneg ha0.le (sub_nonneg.mpr ha)]
  have ha3 : a^2 ≤ a^3 := by nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha)]
  have hs0 : 0 < sampleSlack g := sampleSlack_pos hg0
  have hxi0 := pairSlack_pos hg ha
  have hB0 : 0 ≤ sampleSize g a := by linarith [sampleSize_large hg ha]
  have hX : 1+sampleSize g a+(sampleSlack g)⁻¹+(pairSlack g a)⁻¹ ≤ 10^9*a^3 := by
    rw [hs,hxi]
    nlinarith only [hB,hxiBound,ha,ha2,ha3,hga]
  unfold samplerThreshold
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ C*(10^9*a^3)^2 := by gcongr
    _ = _ := by ring

private lemma tower_threshold {C g : ℝ} (hC : 0 < C) {i : ℕ}
    (hg : 1 ≤ g) (hga : g ≤ (powTower i : ℝ))
    (h0 : C*10^18/Real.log 2 ≤ (powTower i : ℝ)) :
    samplerThreshold C g (powTower i) ≤ (powTower (i+4) : ℝ) := by
  let a : ℝ := powTower i
  have ha : 1 ≤ a := hg.trans hga
  have ha0 : 0 < a := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : C*10^18 ≤ a^2 * Real.log 2 := by
    apply ((div_le_iff₀ hlog2).1 h0).trans
    apply mul_le_mul_of_nonneg_right _ hlog2.le
    nlinarith only [mul_nonneg ha0.le (sub_nonneg.mpr ha)]
  calc
    _ ≤ Real.exp (C*10^18*a^6) := threshold_poly hC hg hga
    _ ≤ Real.exp ((powTower (i+3) : ℝ)*Real.log 2) := by
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ a^6 by positivity)
      have h2 := mul_le_mul_of_nonneg_right (tower_step_power i) hlog2.le
      change a^8*Real.log 2 ≤ _ at h2
      calc
        _ ≤ a^2*Real.log 2*a^6 := h1
        _ = a^8*Real.log 2 := by ring
        _ ≤ _ := h2
    _ = _ := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      change (2 : ℝ)^powTower (i+3) = ((2^powTower (i+3) : ℕ) : ℝ)
      norm_cast

private noncomputable def phaseGain (j : ℕ) : ℝ := 1+j*stepGain

private lemma phaseGain_lower (j : ℕ) : 1 ≤ phaseGain j := by
  unfold phaseGain
  linarith only [mul_nonneg (Nat.cast_nonneg j) stepGain_pos.le]

private lemma phaseGain_le_tower (L j : ℕ) : phaseGain j ≤ (powTower (L+4*j) : ℝ) := by
  refine (show phaseGain j ≤ (L+4*j : ℕ)+(1 : ℝ) from ?_).trans (tower_cast_ge (L+4*j))
  unfold phaseGain
  push_cast
  have h := mul_le_mul_of_nonneg_left (show stepGain ≤ 1 by norm_num [stepGain]) (Nat.cast_nonneg j)
  linarith only [h,(Nat.cast_nonneg L : (0 : ℝ) ≤ L),(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

private lemma iterated_bound {C : ℝ} (hC : 0 < C) (hSampler : CanSample C)
    (L : ℕ) (hL : 200 ≤ (L : ℝ)) (hL' : C*10^18/Real.log 2 ≤ (L : ℝ)) (j : ℕ) :
    HasForwardBound (phaseGain j) (powTower (L+4*j)) := by
  induction j with
  | zero =>
    simpa only [phaseGain, Nat.cast_zero, zero_mul, add_zero, Nat.mul_zero] using
      bound_mono_shift (by norm_num : (0 : ℝ) < 1)
        ((by norm_num : (1 : ℝ) ≤ 200).trans (hL.trans (by linarith [tower_cast_ge L])))
        (by norm_num : (0 : ℝ) ≤ 1) one_one_bound
  | succ j ih =>
    let i := L+4*j
    let a : ℝ := powTower i
    let g := phaseGain j
    have hi : (L : ℝ) ≤ a := by
      have hLnum : L ≤ i := by unfold i; omega
      have h' : (L : ℝ) ≤ (i : ℝ) := by exact_mod_cast hLnum
      exact h'.trans (by linarith [tower_cast_ge i])
    have ha200 := hL.trans hi
    have hg := phaseGain_lower j
    have hga : g ≤ a := phaseGain_le_tower L j
    have ha1 : 1 ≤ a := by linarith
    have hbig : a^2 ≤ (powTower (i+4) : ℝ) :=
      (tower_cast_square i).trans (tower_cast_mono (by omega : i+1 ≤ i+4))
    have hcmp : 100*(a+1) ≤ a^2 := by nlinarith [sq_nonneg (a-200)]
    have ha'1 : 4*a ≤ (powTower (i+4) : ℝ) := (by linarith only [hcmp,ha200] : 4*a ≤ a^2).trans hbig
    have ha'2 : 100*(g+1) ≤ (powTower (i+4) : ℝ) := (by linarith only [hcmp,hga] :
      100*(g+1) ≤ a^2).trans hbig
    have hsam := tower_threshold hC hg hga (hL'.trans hi)
    have hNext := bound_step hSampler hg ha1 ha'1 ha'2 hsam ih
    have hInd : i+4 = L+4*(j+1) := by unfold i; omega
    have hGain : g+stepGain = phaseGain (j+1) := by
      dsimp [g, phaseGain]
      push_cast
      ring
    rwa [hInd,hGain] at hNext

end QuasiKernelBounds.Forward

namespace QuasiKernelBounds

open BorelGraphMission Forward

/-- The mean forward-set bound follows from the disjoint-class sampling lemma. -/
theorem forwardSetMean_of_sampler (hSampler : HasDisjointClassSampler) :
    ∃ c d₀ : ℝ, 0 < c ∧ 0 < d₀ ∧
      ∀ (n k : ℕ) (D : Digraph (Fin n)) (label : Fin n → Fin k),
        0 < n → IsOriented D → ProperLabeling D label → Function.Surjective label →
        ∀ b : ℝ, d₀ ≤ b → meanUnderlyingDegree D ≤ b →
          c * (n : ℝ) * (iterLogFactor b : ℝ) / b ≤ meanForwardSet D label ∧
            ∃ S : Finset (Fin n), InducedAcyclic D S ∧
              c * (n : ℝ) * (iterLogFactor b : ℝ) / b ≤ (S.card : ℝ) := by
  obtain ⟨C,hC,hSam⟩ := hSampler
  let K := max 200 (C*10^18/Real.log 2)
  let L : ℕ := ⌈K⌉₊
  have hL : 200 ≤ (L : ℝ) := (le_max_left _ _).trans (Nat.le_ceil K)
  have hL' : C*10^18/Real.log 2 ≤ (L : ℝ) := (le_max_right _ _).trans (Nat.le_ceil K)
  let d₀ := (powTower (2*(L+6)) : ℝ)+1
  let c := stepGain/32
  have hd₀ : 0 < d₀ := by positivity
  refine ⟨c,d₀,div_pos stepGain_pos (by norm_num),hd₀,?_⟩
  intro n k D lab hn hD hlab _ b hb hmean
  let ell := iterLogFactor b
  have hb0 : 0 < b := hd₀.trans_le hb
  have hell : 2*(L+6) ≤ ell := by
    by_contra! h
    have ht := le_tower_of_iterLogFactor_le (k := 2*(L+6)) (by omega : ell ≤ 2*(L+6)+1)
    dsimp [d₀] at hb
    linarith
  let j := (ell - (L+2))/4
  have hI : L+4*j+1 < ell := by
    unfold j
    omega
  have hj : ell ≤ 16*j := by
    unfold j
    omega
  have hta : (powTower (L+4*j) : ℝ) ≤ b := by
    by_contra! h
    exact (not_le_of_gt hI) (iterLogFactor_le_of_le_tower h.le)
  let a : ℝ := powTower (L+4*j)
  let g := phaseGain j
  let d := meanUnderlyingDegree D
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast powTower_pos (L+4*j)
  have hd' : d = 2*arcCount D/(n : ℝ) := by
    simpa only [d,Fintype.card_fin] using mean_degree_eq D hD
  have hd : 0 ≤ d := by rw [hd']; exact div_nonneg (mul_nonneg (by norm_num) (arcCount_nonneg D)) hn0.le
  have hm : d*(n : ℝ) = 2*arcCount D := by
    rw [hd',div_mul_cancel₀ _ hn0.ne']
  have hBase := iterated_bound hC hSam L hL hL' j n k D lab hD hlab
  change g*(n : ℝ)^2/(2*arcCount D+a*n) ≤ meanForwardSet D lab at hBase
  rw [quotient_by_degree _ _ _ _ _ hn0 hm] at hBase
  have hG : (stepGain/16)*(ell : ℝ) ≤ g := by
    have hj' : (ell : ℝ) ≤ 16*(j : ℝ) := by exact_mod_cast hj
    have hmul := mul_le_mul_of_nonneg_left hj' (div_nonneg stepGain_pos.le (by norm_num : (0 : ℝ) ≤ 16))
    unfold g phaseGain
    nlinarith only [hmul]
  have hF : c*(n : ℝ)*(ell : ℝ)/b ≤ meanForwardSet D lab := by
    calc
      _ = ((stepGain/16)*(ell : ℝ))*(n : ℝ)/(2*b) := by unfold c; ring
      _ ≤ g*(n : ℝ)/(2*b) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hG hn0.le) (by positivity)
      _ ≤ g*(n : ℝ)/(d+a) := by
        have hg : 0 ≤ g := zero_le_one.trans (phaseGain_lower j)
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        linarith only [hmean,hta]
      _ ≤ _ := hBase
  exact ⟨hF, lower_bound_acyclic D lab hF⟩

end QuasiKernelBounds

/- QuasiKernelBounds.SamplerTournamentDegree -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission
open scoped BigOperators

/-- A tournament has exactly one of the two possible arcs at each pair of
distinct vertices. -/
def IsTournament {V : Type*} (D : Digraph V) : Prop :=
  IsOriented D ∧ ∀ ⦃x y : V⦄, x ≠ y → D.Adj x y

noncomputable def outDegree {V : Type*} [Fintype V] (D : Digraph V) (x : V) : ℕ := by
  classical
  exact (outNeighborsWithin D Finset.univ x).card

lemma outDegree_le {V : Type*} [Fintype V] (D : Digraph V) (x : V) :
    outDegree D x < Fintype.card V := by
  classical
  change (Finset.univ.filter (D.Arc x)).card < Fintype.card V
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
  intro h
  have hx : x ∈ Finset.univ.filter (D.Arc x) := by rw [h]; exact Finset.mem_univ x
  exact D.loopless x (Finset.mem_filter.mp hx).2

private lemma twice_sum_subdegree {V : Type*} (D : Digraph V) (hD : IsTournament D)
    (S : Finset V) :
    2 * (∑ x ∈ S, (outNeighborsWithin D S x).card) = S.card * S.card - S.card := by
  classical
  let A := S.offDiag.filter (fun z => D.Arc z.1 z.2)
  let B := S.offDiag.filter (fun z => ¬ D.Arc z.1 z.2)
  have hcards : A.card + B.card = S.card * S.card - S.card := by
    rw [← Finset.offDiag_card]
    exact Finset.card_filter_add_card_filter_not _
  have hswap : A.map (Equiv.prodComm V V).toEmbedding = B := by
    ext z
    obtain ⟨x, y⟩ := z
    simp only [A, B, Finset.mem_map, Finset.mem_filter, Finset.mem_offDiag,
      Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb, hab⟩, hArc⟩, hb', ha'⟩
      subst a
      subst b
      exact ⟨⟨hb, ha, hab.symm⟩, hD.1 hArc⟩
    · rintro ⟨⟨hx, hy, hxy⟩, hn⟩
      exact ⟨y, x, ⟨⟨hy, hx, hxy.symm⟩, (hD.2 hxy).resolve_left hn⟩, rfl, rfl⟩
  have hsame : A.card = B.card := by rw [← hswap, Finset.card_map]
  have hfib (x : V) (hx : x ∈ S) :
      (A.filter (fun z => z.1 = x)).card = (outNeighborsWithin D S x).card := by
    let e : V ↪ V × V := ⟨fun y => (x, y), fun a b h => congrArg Prod.snd h⟩
    have he : (outNeighborsWithin D S x).map e = A.filter (fun z => z.1 = x) := by
      ext z
      obtain ⟨u, v⟩ := z
      simp only [A, outNeighborsWithin, Finset.mem_map, Finset.mem_filter, Finset.mem_offDiag,
        e, Function.Embedding.coeFn_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨y, ⟨hy, ha⟩, rfl, rfl⟩
        exact ⟨⟨⟨hx, hy, fun h => D.loopless x (h ▸ ha)⟩, ha⟩, rfl⟩
      · rintro ⟨⟨⟨_, hv, _⟩, ha⟩, rfl⟩
        exact ⟨v, ⟨hv, ha⟩, rfl, rfl⟩
    rw [← he, Finset.card_map]
  have hA : A.card = ∑ x ∈ S, (outNeighborsWithin D S x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S) (s := A)
      (by intro z hz; exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hz).1).1)]
    exact Finset.sum_congr rfl hfib
  omega

private theorem subset_card_le_of_outdegree {V : Type*} [Fintype V] (D : Digraph V)
    (hD : IsTournament D) (S : Finset V) (d : ℕ)
    (hdegree : ∀ x ∈ S, outDegree D x ≤ d) (hne : S.Nonempty) :
    S.card - 1 ≤ 2 * d := by
  classical
  have hb : (∑ x ∈ S, (outNeighborsWithin D S x).card) ≤ S.card * d := by
    calc
      _ ≤ ∑ x ∈ S, d := Finset.sum_le_sum fun x hx => (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hdegree x hx)
      _ = _ := by simp
  have h := twice_sum_subdegree D hD S
  have h' : (S.card - 1) * S.card ≤ (2 * d) * S.card := by
    rw [Nat.sub_mul, one_mul, ← h]
    calc
      _ ≤ 2 * (S.card * d) := Nat.mul_le_mul_left 2 hb
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right h' hne.card_pos

private noncomputable def degreeRank {m : ℕ} (D : Digraph (Fin m)) : Equiv.Perm (Fin m) :=
  rankEmbedding (α := ℕ ×ₗ Fin m)
    ⟨fun x => toLex (outDegree D x, x),
      fun _ _ h => congrArg (fun a : ℕ ×ₗ Fin m => (ofLex a).2) h⟩

private theorem degreeRank_le_twice {m : ℕ} (D : Digraph (Fin m)) (hD : IsTournament D)
    (v : Fin m) : (degreeRank D v).val ≤ 2 * outDegree D v := by
  classical
  let r := degreeRank D
  let S := (Finset.Iic (r v)).map r.symm.toEmbedding
  have hS (x : Fin m) : x ∈ S ↔ r x ≤ r v := by
    simp [S, Finset.mem_map_equiv]
  have hcard : S.card = (r v).val + 1 := by
    simp [S, Fin.card_Iic]
  have hv : v ∈ S := (hS v).mpr le_rfl
  have hlo (x : Fin m) (hx : x ∈ S) : outDegree D x ≤ outDegree D v := by
    by_contra h
    have hvx : r v < r x := by
      apply (rankEmbedding_lt_iff _ _ _).2
      exact Prod.Lex.left _ _ (lt_of_not_ge h)
    exact hvx.not_ge ((hS x).mp hx)
  have hc := subset_card_le_of_outdegree D hD S (outDegree D v) hlo ⟨v, hv⟩
  rw [hcard] at hc
  change (r v).val ≤ 2 * outDegree D v
  omega

private lemma sum_log_range_lower (m : ℕ) :
    (m : ℝ) * (Real.log m - 1) ≤ ∑ i ∈ Finset.range m, Real.log (i + 1) := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    rcases m with _ | m
    · simp
    · have hp : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hq : (0 : ℝ) < (m + 1 : ℕ) + 1 := by positivity
      have hh := Real.log_le_sub_one_of_pos (div_pos hq hp)
      rw [Real.log_div hq.ne' hp.ne'] at hh
      have hd : ((m + 1 : ℕ) + 1 : ℝ) / (m + 1 : ℕ) - 1 = 1 / (m + 1 : ℕ) := by
        field_simp
        <;> ring
      rw [hd] at hh
      have hh' : (↑(m + 1 : ℕ) : ℝ) *
          (Real.log ((m + 1 : ℕ) + 1) - Real.log (m + 1 : ℕ)) ≤ 1 := by
        calc
          _ ≤ ((m + 1 : ℕ) : ℝ) * (1 / (m + 1 : ℕ)) := mul_le_mul_of_nonneg_left hh hp.le
          _ = 1 := by field_simp
      linarith only [hm, hh']

theorem avg_log_outdegree {m : ℕ} (hm : 0 < m) (D : Digraph (Fin m)) (hD : IsTournament D) :
    Real.log ((m : ℝ) + 1) - 3 ≤ flatMean (fun v => Real.log ((outDegree D v : ℝ) + 1)) := by
  classical
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have ha : flatMean (fun i : Fin m => Real.log ((i.val : ℝ) + 1)) ≥ Real.log m - 1 := by
    unfold flatMean
    rw [Fintype.card_fin]
    apply (le_div_iff₀ hmR).2
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.log ((i : ℝ) + 1))]
    simpa [mul_comm] using sum_log_range_lower m
  have hcomp (v : Fin m) :
      Real.log (((degreeRank D v).val : ℝ) + 1) - Real.log 2 ≤
        Real.log ((outDegree D v : ℝ) + 1) := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
    have h := degreeRank_le_twice D hD v
    have h' : ((degreeRank D v).val : ℝ) ≤ 2 * (outDegree D v : ℝ) := by exact_mod_cast h
    linarith only [h']
  have havg := flatMean_mono hcomp
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simp_rw [sub_eq_add_neg] at havg
  rw [flatMean_add_const, flatMean_equiv (degreeRank D)
    (fun i : Fin m => Real.log ((i.val : ℝ) + 1))] at havg
  have hshift : Real.log ((m : ℝ) + 1) ≤ Real.log m + Real.log 2 := by
    rw [← Real.log_mul hmR.ne' (by norm_num : (2:ℝ) ≠ 0)]
    apply Real.log_le_log (by positivity)
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith only [h1]
  linarith only [havg, ha, hshift, hlog2]

end QuasiKernelBounds

/- QuasiKernelBounds.SamplerTournamentOrder -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission
open scoped BigOperators

theorem exists_forwardMaximum {V : Type*} [Fintype V] {k : ℕ} (D : Digraph V)
    (label : V → Fin k) (order : Equiv.Perm (Fin k)) :
    ∃ S : Finset V, IsForward D label order S ∧ S.card = forwardMaximum D label order := by
  classical
  let options := ((Finset.univ : Finset V).powerset.filter (IsForward D label order))
  have h : options.Nonempty := ⟨∅, by simp [options, IsForward]⟩
  obtain ⟨S, hS, he⟩ := options.exists_mem_eq_sup h Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, he.symm⟩

theorem card_le_forwardMaximum {V : Type*} [Fintype V] {k : ℕ} (D : Digraph V)
    (label : V → Fin k) (order : Equiv.Perm (Fin k)) (S : Finset V)
    (h : IsForward D label order S) : S.card ≤ forwardMaximum D label order := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h⟩)

/-- Relabel an induced subgraph along an embedding of vertex types. -/
def pullDigraph {V U : Type*} (D : Digraph V) (f : U → V) : Digraph U where
  Arc x y := D.Arc (f x) (f y)
  loopless x := D.loopless (f x)

theorem IsTournament.pull {V U : Type*} {D : Digraph V} (h : IsTournament D)
    (e : U ↪ V) : IsTournament (pullDigraph D e) := by
  refine ⟨fun _ _ hx => h.1 hx, ?_⟩
  intro x y hxy
  exact h.2 (fun he => hxy (e.injective he))

noncomputable def outEmbedding {m : ℕ} (D : Digraph (Fin m)) (v : Fin m) :
    Fin (outDegree D v) ↪ Fin m :=
  ((outNeighborsWithin D Finset.univ v).orderIsoOfFin rfl).toEquiv.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩

theorem outEmbedding_arc {m : ℕ} (D : Digraph (Fin m)) (v : Fin m) (i : Fin (outDegree D v)) :
    D.Arc v (outEmbedding D v i) := by
  classical
  exact (Finset.mem_filter.mp
    (((outNeighborsWithin D Finset.univ v).orderIsoOfFin rfl) i).property).2

private theorem outEmbedding_ne {m : ℕ} (D : Digraph (Fin m)) (v : Fin m) (i : Fin (outDegree D v)) :
    outEmbedding D v i ≠ v := by
  intro he
  apply D.loopless v
  simpa only [he] using outEmbedding_arc D v i

private def firstOrder {m : ℕ} (v : Fin (m + 1)) (ρ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  (Equiv.Perm.decomposeFin.symm (v, ρ)).symm

private theorem firstOrder_zero {m : ℕ} (v : Fin (m + 1)) (ρ : Equiv.Perm (Fin m)) :
    firstOrder v ρ v = 0 := by
  unfold firstOrder
  apply (Equiv.Perm.decomposeFin.symm (v, ρ)).injective
  simp

private noncomputable def removeFirst {m : ℕ} (v : Fin (m + 1)) (x : Fin (m + 1))
    (h : x ≠ v) : Fin m :=
  (Equiv.swap 0 v x).pred (by
    intro hzero
    apply h
    have h' := congrArg (Equiv.swap 0 v) hzero
    simpa using h')

private theorem swap_removeFirst {m : ℕ} (v : Fin (m + 1)) (x : Fin (m + 1)) (h : x ≠ v) :
    Equiv.swap 0 v (removeFirst v x h).succ = x := by
  simp [removeFirst]

private theorem firstOrder_removeFirst {m : ℕ} (v : Fin (m + 1)) (ρ : Equiv.Perm (Fin m))
    (x : Fin (m + 1)) (h : x ≠ v) :
    firstOrder v ρ x = (ρ.symm (removeFirst v x h)).succ := by
  unfold firstOrder
  apply (Equiv.Perm.decomposeFin.symm (v, ρ)).injective
  simp [swap_removeFirst]

private noncomputable def outInRest {m : ℕ} (D : Digraph (Fin (m + 1))) (v : Fin (m + 1)) :
    Fin (outDegree D v) ↪ Fin m := by
  let e := outEmbedding D v
  let hv (i : Fin (outDegree D v)) : e i ≠ v := outEmbedding_ne D v i
  refine ⟨fun i => removeFirst v (e i) (hv i), fun i j hij => ?_⟩
  apply e.injective
  simpa only [swap_removeFirst] using congrArg (fun t : Fin m => Equiv.swap 0 v t.succ) hij

private lemma firstOrder_out {m : ℕ} (D : Digraph (Fin (m + 1))) (v : Fin (m + 1))
    (ρ : Equiv.Perm (Fin m)) (i : Fin (outDegree D v)) :
    firstOrder v ρ (outEmbedding D v i) = (ρ.symm (outInRest D v i)).succ :=
  firstOrder_removeFirst v ρ _ (outEmbedding_ne D v i)

private theorem max_first_ge {m : ℕ} (D : Digraph (Fin (m + 1))) (hD : IsTournament D)
    (v : Fin (m + 1)) (ρ : Equiv.Perm (Fin m)) :
    1 + forwardMaximum (pullDigraph D (outEmbedding D v)) id
      (restrictOrder (outInRest D v) ρ.symm) ≤ forwardMaximum D id (firstOrder v ρ) := by
  classical
  let e := outEmbedding D v
  have hne (i : Fin (outDegree D v)) : e i ≠ v := outEmbedding_ne D v i
  obtain ⟨S, hS, hcard⟩ := exists_forwardMaximum (pullDigraph D e) id
    (restrictOrder (outInRest D v) ρ.symm)
  let Q := insert v (S.map e)
  have hv : v ∉ S.map e := by
    intro hv
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hv
    exact hne i hi
  have hQ : IsForward D id (firstOrder v ρ) Q := by
    intro x y hx hy hxy
    rcases Finset.mem_insert.mp hx with hx | hx <;> rcases Finset.mem_insert.mp hy with hy | hy
    · exact (D.loopless v (by simpa only [hx, hy] using hxy)).elim
    · subst x
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hy
      subst y
      change firstOrder v ρ v < firstOrder v ρ (outEmbedding D v j)
      rw [firstOrder_zero, firstOrder_out]
      exact Fin.succ_pos _
    · subst y
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
      subst x
      exact (hD.1 (outEmbedding_arc D v i) hxy).elim
    · obtain ⟨i, hi, hei⟩ := Finset.mem_map.mp hx
      obtain ⟨j, hj, hej⟩ := Finset.mem_map.mp hy
      subst x
      subst y
      have h := (restrictOrder_lt_iff (outInRest D v) ρ.symm i j).mp (hS hi hj hxy)
      change firstOrder v ρ (outEmbedding D v i) < firstOrder v ρ (outEmbedding D v j)
      simpa only [firstOrder_out, Fin.succ_lt_succ_iff] using h
  have hh := card_le_forwardMaximum D id (firstOrder v ρ) Q hQ
  simpa [Q, Finset.card_insert_of_notMem hv, hcard, Nat.add_comm] using hh

private def orderFromFirst {m : ℕ} : (Fin (m + 1) × Equiv.Perm (Fin m)) ≃ Equiv.Perm (Fin (m + 1)) :=
  Equiv.Perm.decomposeFin.symm.trans
    ⟨Equiv.symm, Equiv.symm, Equiv.symm_symm, Equiv.symm_symm⟩

private lemma flatMean_prod {V W : Type*} [Fintype V] [Fintype W] (f : V × W → ℝ) :
    flatMean f = flatMean (fun x => flatMean (fun y => f (x, y))) := by
  simp only [flatMean, Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul, ← Finset.sum_div]
  ring

set_option maxHeartbeats 500000 in
private theorem mean_first_ge {m : ℕ} (D : Digraph (Fin (m + 1))) (hD : IsTournament D) :
    1 + flatMean (fun v => meanForwardSet (pullDigraph D (outEmbedding D v)) id) ≤
      meanForwardSet D id := by
  have h := flatMean_equiv (orderFromFirst (m := m)) (fun π => (forwardMaximum D id π : ℝ))
  change flatMean (fun v : Fin (m + 1) × Equiv.Perm (Fin m) =>
    (forwardMaximum D id (firstOrder v.1 v.2) : ℝ)) = meanForwardSet D id at h
  rw [flatMean_prod] at h
  rw [← h, add_comm 1, ← flatMean_add_const]
  apply flatMean_mono
  intro v
  let hsymm : Equiv.Perm (Equiv.Perm (Fin m)) :=
    ⟨Equiv.symm, Equiv.symm, Equiv.symm_symm, Equiv.symm_symm⟩
  have hm : flatMean (fun ρ : Equiv.Perm (Fin m) => (forwardMaximum (pullDigraph D (outEmbedding D v)) id
        (restrictOrder (outInRest D v) ρ.symm) : ℝ)) =
      meanForwardSet (pullDigraph D (outEmbedding D v)) id := by
    change flatMean (fun ρ => (forwardMaximum (pullDigraph D (outEmbedding D v)) id
      (restrictOrder (outInRest D v) (hsymm ρ)) : ℝ)) = _
    rw [flatMean_equiv hsymm (fun ρ => (forwardMaximum (pullDigraph D (outEmbedding D v)) id
      (restrictOrder (outInRest D v) ρ) : ℝ))]
    exact flatMean_restrictOrder (outInRest D v)
      (fun ρ => (forwardMaximum (pullDigraph D (outEmbedding D v)) id ρ : ℝ))
  rw [← hm, ← flatMean_add_const]
  apply flatMean_mono
  intro ρ
  have hcast := (Nat.cast_le (α := ℝ)).mpr (max_first_ge D hD v ρ)
  simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hcast

theorem mean_forward_tournament_log (m : ℕ) (D : Digraph (Fin m)) (hD : IsTournament D) :
    (1 / 3 : ℝ) * Real.log ((m : ℝ) + 1) ≤ meanForwardSet D id := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Real.log_one, mul_zero]
      unfold meanForwardSet
      positivity
    | succ m =>
      have hdeg (v : Fin (m + 1)) : outDegree D v < m + 1 := by
        simpa using outDegree_le D v
      have hsub (v : Fin (m + 1)) :
          (1 / 3 : ℝ) * Real.log ((outDegree D v : ℝ) + 1) ≤
            meanForwardSet (pullDigraph D (outEmbedding D v)) id :=
        ih _ (hdeg v) _ (hD.pull _)
      have hs := flatMean_mono hsub
      rw [flatMean_mul_left] at hs
      have hd := avg_log_outdegree (m := m + 1) (by omega) D hD
      have hfirst := mean_first_ge D hD
      linarith only [hs, hd, hfirst]

end QuasiKernelBounds

/- QuasiKernelBounds.SamplerMinimax -/
set_option autoImplicit false

namespace QuasiKernelBounds.FiniteLaw

open scoped BigOperators

private noncomputable def linearScore {I : Type*} [Fintype I] (a : I → ℝ) :
    (I → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, a i • LinearMap.proj i

private theorem linearScore_apply {I : Type*} [Fintype I] (a x : I → ℝ) :
    linearScore a x = ∑ i, a i * x i := by
  simp [linearScore, LinearMap.sum_apply]

/-- The finite minimax step. If every input law admits a pure response with
the stated payoff, one mixed response works against every pure input. -/
theorem exists_mixed_response {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (payoff : I → J → ℝ) (a : ℝ)
    (h : ∀ p : FiniteLaw I, ∃ j, a ≤ p.mean (fun i => payoff i j)) :
    ∃ q : FiniteLaw J, ∀ i, a ≤ q.mean (payoff i) := by
  classical
  let X := stdSimplex ℝ I
  let Y := stdSimplex ℝ J
  let score (p : I → ℝ) (q : J → ℝ) := ∑ i, p i * (∑ j, q j * payoff i j)
  have hleft (q : J → ℝ) :
      (fun p => score p q) = linearScore (fun i => ∑ j, q j * payoff i j) := by
    funext p
    simp [score, linearScore_apply, mul_comm]
  have hright (p : I → ℝ) :
      score p = linearScore (fun j => ∑ i, p i * payoff i j) := by
    funext q
    simp only [score, linearScore_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hLc (q : J → ℝ) : Continuous (fun p => score p q) := by
    unfold score
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
  have hRc (p : I → ℝ) : Continuous (score p) := by
    unfold score
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const)
  have hX : X.Nonempty := ⟨Pi.single (Classical.choice (inferInstance : Nonempty I)) 1,
    single_mem_stdSimplex _ _⟩
  have hY : Y.Nonempty := ⟨Pi.single (Classical.choice (inferInstance : Nonempty J)) 1,
    single_mem_stdSimplex _ _⟩
  obtain ⟨p, hp, q, hq, hopt⟩ := Sion.exists_isSaddlePointOn (f := score)
    hX (convex_stdSimplex ℝ I) (isCompact_stdSimplex ℝ I)
    (fun q _ => (hLc q).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun q _ => by rw [hleft q]; exact ((linearScore _).convexOn (convex_stdSimplex ℝ I)).quasiconvexOn)
    (convex_stdSimplex ℝ J) hY (isCompact_stdSimplex ℝ J)
    (fun p _ => (hRc p).upperSemicontinuous.upperSemicontinuousOn _)
    (fun p _ => by rw [hright p]; exact ((linearScore _).concaveOn (convex_stdSimplex ℝ J)).quasiconcaveOn)
  obtain ⟨j, hj⟩ := h ⟨p, hp.1, hp.2⟩
  refine ⟨⟨q, hq.1, hq.2⟩, fun i => ?_⟩
  have hopt' := hopt (Pi.single i 1) (single_mem_stdSimplex _ _)
    (Pi.single j 1) (single_mem_stdSimplex _ _)
  have hleft' : score p (Pi.single j 1) = (⟨p, hp.1, hp.2⟩ : FiniteLaw I).mean (fun i => payoff i j) := by
    simp [score, mean, Pi.single_apply, ite_mul, eq_comm]
  have hright' : score (Pi.single i 1) q = (⟨q, hq.1, hq.2⟩ : FiniteLaw J).mean (payoff i) := by
    simp [score, mean, Pi.single_apply, ite_mul, eq_comm]
  rw [hleft', hright'] at hopt'
  exact hj.trans hopt'

end QuasiKernelBounds.FiniteLaw

/- QuasiKernelBounds.SamplerProductLaw -/
set_option autoImplicit false

namespace QuasiKernelBounds.FiniteLaw

open scoped BigOperators

variable {Ω Υ : Type*} [Fintype Ω] [Fintype Υ]

theorem mean_finset_sum {I : Type*} (law : FiniteLaw Ω) (S : Finset I) (f : I → Ω → ℝ) :
    law.mean (fun ω => ∑ i ∈ S, f i ω) = ∑ i ∈ S, law.mean (f i) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem prob_join {X : Ω → Type*} [∀ ω, Fintype (X ω)] (law : FiniteLaw Ω)
    (next : ∀ ω, FiniteLaw (X ω)) (event : (Σ ω, X ω) → Prop) :
    (law.join next).prob event = law.mean (fun ω => (next ω).prob fun x => event ⟨ω, x⟩) := by
  classical
  simp_rw [prob]
  exact law.mean_join next _

theorem prob_map (law : FiniteLaw Ω) (f : Ω → Υ) (event : Υ → Prop) :
    (law.map f).prob event = law.prob (fun x => event (f x)) := by
  classical
  simp_rw [prob]
  exact law.mean_map f _

/-- The product of two finite probability laws. -/
def tensor (law : FiniteLaw Ω) (other : FiniteLaw Υ) : FiniteLaw (Ω × Υ) where
  mass := fun x => law.mass x.1 * other.mass x.2
  nonneg := fun x => mul_nonneg (law.nonneg x.1) (other.nonneg x.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, other.sum_one, mul_one]
    exact law.sum_one

theorem mean_tensor (law : FiniteLaw Ω) (other : FiniteLaw Υ) (f : Ω × Υ → ℝ) :
    (law.tensor other).mean f = law.mean (fun x => other.mean (fun y => f (x, y))) := by
  rw [mean, Fintype.sum_prod_type]
  simp_rw [tensor, mul_assoc, ← Finset.mul_sum]
  rfl

theorem prob_tensor (law : FiniteLaw Ω) (other : FiniteLaw Υ) (event : Ω × Υ → Prop) :
    (law.tensor other).prob event = law.mean (fun x => other.prob (fun y => event (x, y))) := by
  classical
  simp only [prob]
  exact law.mean_tensor other _

theorem prob_tensor_and (law : FiniteLaw Ω) (other : FiniteLaw Υ) (a : Ω → Prop)
    (b : Υ → Prop) :
    (law.tensor other).prob (fun p => a p.1 ∧ b p.2) = law.prob a * other.prob b := by
  classical
  rw [prob_tensor]
  change law.mean (fun x => other.prob (fun y => a x ∧ b y)) =
    law.mean (fun x => if a x then 1 else 0) * other.prob b
  rw [mul_comm, ← law.mean_mul_left]
  apply law.mean_congr
  intro x _
  by_cases hx : a x
  · simp only [hx, true_and]
    simp
  · simp only [hx, false_and, if_false, mul_zero]
    simp [prob]

@[simp] theorem prob_true (law : FiniteLaw Ω) : law.prob (fun _ => True) = 1 := by
  simp [prob]

@[simp] theorem prob_false (law : FiniteLaw Ω) : law.prob (fun _ => False) = 0 := by
  simp [prob]

theorem prob_markov (law : FiniteLaw Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    {a : ℝ} (ha : 0 < a) : law.prob (fun ω => a ≤ f ω) ≤ law.mean f / a := by
  classical
  apply (le_div_iff₀ ha).2
  rw [mul_comm, prob, ← law.mean_mul_left]
  apply law.mean_mono
  intro ω
  by_cases h : a ≤ f ω
  · simpa [h] using h
  · simpa [h] using hf ω

/-- Draw independent coordinates with the indicated individual laws. -/
def product {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]
    (law : ∀ i, FiniteLaw (X i)) : FiniteLaw (∀ i, X i) where
  mass := fun x => ∏ i, (law i).mass (x i)
  nonneg := fun x => Finset.prod_nonneg fun i _ => (law i).nonneg _
  sum_one := by
    rw [← Fintype.prod_sum]
    simp_rw [FiniteLaw.sum_one]
    simp

/-- A coordinatewise event has the product of its separate probabilities. -/
theorem prob_product {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]
    (law : ∀ i, FiniteLaw (X i)) (event : ∀ i, X i → Prop) :
    (product law).prob (fun x => ∀ i, event i (x i)) = ∏ i, (law i).prob (event i) := by
  classical
  simp_rw [prob, mean, Fintype.prod_sum, product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]
  congr 1
  by_cases h : ∀ i, event i (x i)
  · simp [h]
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    have hn : ¬ ∀ j, event j (x j) := fun hall => hi (hall i)
    rw [if_neg hn]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

theorem prob_product_one {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (law : I → FiniteLaw X) (i : I) (p : X → Prop) :
    (product law).prob (fun x => p (x i)) = (law i).prob p := by
  classical
  let e (j : I) (x : X) : Prop := if j = i then p x else True
  have h (x : I → X) : p (x i) ↔ ∀ j, e j (x j) := by
    constructor
    · intro hx j
      by_cases hj : j = i
      · subst j; simpa [e] using hx
      · simp [e, hj]
    · intro h
      simpa [e] using h i
  rw [(product law).prob_congr (fun x _ => h x), prob_product]
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [e, hj]) (by simp)]
  simp [e]

theorem prob_product_two {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (law : I → FiniteLaw X) {i j : I} (hij : i ≠ j) (p q : X → Prop) :
    (product law).prob (fun x => p (x i) ∧ q (x j)) = (law i).prob p * (law j).prob q := by
  classical
  let e (a : I) (x : X) : Prop := if a = i then p x else if a = j then q x else True
  have h (x : I → X) : p (x i) ∧ q (x j) ↔ ∀ a, e a (x a) := by
    constructor
    · rintro ⟨hp,hq⟩ a
      by_cases hi : a = i
      · subst a; simpa [e] using hp
      · by_cases hj : a = j
        · subst a; simpa [e, hi] using hq
        · simp [e, hi, hj]
    · intro hs
      exact ⟨by simpa [e] using hs i, by simpa [e, hij.symm] using hs j⟩
  rw [(product law).prob_congr (fun x _ => h x), prob_product]
  have hsub : ({i, j} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub (fun k _ hk => by
    have hki : k ≠ i := fun hh => hk (by simp [hh])
    have hkj : k ≠ j := fun hh => hk (by simp [hh])
    simp [e, hki, hkj])]
  simp [e, hij, hij.symm]

/-- A Bernoulli draw with a given real probability of true. -/
def coin (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) : FiniteLaw Bool where
  mass := fun b => if b then p else 1 - p
  nonneg := fun b => by cases b <;> simp [hp, hq]
  sum_one := by
    simp [Fintype.sum_bool]

@[simp] theorem prob_coin_true (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    (coin p hp hq).prob (fun b => b = true) = p := by
  classical
  simp [prob, mean, coin, Fintype.sum_bool]

theorem prob_uniform_eq [Nonempty Ω] [DecidableEq Ω] (a : Ω) :
    (uniform : FiniteLaw Ω).prob (fun x => x = a) = 1 / Fintype.card Ω := by
  classical
  rw [prob, uniform_mean]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

end QuasiKernelBounds.FiniteLaw

/- QuasiKernelBounds.SamplerTournamentWeights -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission
open scoped BigOperators

/-- A deterministic choice of a forward set for each order of the vertices. -/
abbrev ForwardRule {m : ℕ} (D : Digraph (Fin m)) :=
  (π : Equiv.Perm (Fin m)) → {S : Finset (Fin m) // IsForward D id π S}

noncomputable instance forwardSetFintype {m : ℕ} (D : Digraph (Fin m))
    (π : Equiv.Perm (Fin m)) :
    Fintype {S : Finset (Fin m) // IsForward D id π S} :=
  Fintype.ofFinite _

private theorem forward_singleton {m : ℕ} (D : Digraph (Fin m)) (π : Equiv.Perm (Fin m))
    (x : Fin m) : IsForward D id π {x} := by
  intro a b ha hb hab
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  exact (D.loopless x hab).elim

private noncomputable def subsetEmbedding {m : ℕ} (S : Finset (Fin m)) :
    Fin S.card ↪ Fin m :=
  (S.orderIsoOfFin rfl).toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

private theorem subsetEmbedding_mem {m : ℕ} (S : Finset (Fin m)) (i : Fin S.card) :
    subsetEmbedding S i ∈ S :=
  ((S.orderIsoOfFin rfl) i).property

private theorem map_forward {m t : ℕ} (D : Digraph (Fin m)) (e : Fin t ↪ Fin m)
    (π : Equiv.Perm (Fin m)) (R : Finset (Fin t))
    (hR : IsForward (pullDigraph D e) id (restrictOrder e π) R) :
    IsForward D id π (R.map e) := by
  intro u v hu hv huv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
  exact (restrictOrder_lt_iff e π i j).mp (hR hi hj huv)

private theorem log_one_add_le_twice_sqrt (x : ℝ) (hx : 0 ≤ x) :
    Real.log (x + 1) ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity : 0 < x + 1))
  rw [Real.log_sqrt (by positivity : 0 ≤ x + 1)] at h
  have hs : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
    have hed : x + 1 ≤ (Real.sqrt x + 1)^2 := by
      nlinarith only [Real.sq_sqrt hx, Real.sqrt_nonneg x]
    calc
      _ ≤ Real.sqrt ((Real.sqrt x + 1)^2) := Real.sqrt_le_sqrt hed
      _ = _ := Real.sqrt_sq (by positivity)
  linarith only [h, hs]

private theorem log_lower_from_sqrt (x y : ℝ) (hx : 0 ≤ x) (hy : Real.sqrt x ≤ y) :
    Real.log (x + 1) / 2 ≤ Real.log (y + 1) := by
  have hy0 : 0 ≤ y := (Real.sqrt_nonneg x).trans hy
  have hh : x + 1 ≤ (y + 1)^2 := by
    have hsq : (Real.sqrt x)^2 ≤ y^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (add_nonneg hy0 (Real.sqrt_nonneg x))]
    nlinarith only [Real.sq_sqrt hx, hsq, hy0]
  have h := Real.log_le_log (by positivity : 0 < x + 1) hh
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h]

private theorem prob_eq_sum_mem {m : ℕ} (law : FiniteLaw (Fin m)) (S : Finset (Fin m)) :
    law.prob (fun i => i ∈ S) = ∑ i ∈ S, law.mass i := by
  classical
  simp_rw [FiniteLaw.prob, FiniteLaw.mean, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [show Finset.univ.filter (fun i => i ∈ S) = S by ext i; simp]

/-- Every probability distribution of weights has a deterministic response
rule attaining a logarithmic expected fraction of the total weight. -/
theorem exists_weighted_forward_rule {m : ℕ} (hm : 0 < m) (D : Digraph (Fin m))
    (hD : IsTournament D) (law : FiniteLaw (Fin m)) :
    ∃ rule : ForwardRule D,
      Real.log ((m : ℝ) + 1) / (12 * m) ≤
        flatMean (fun π => law.prob (fun x => x ∈ (rule π).val)) := by
  classical
  let a := Real.log ((m : ℝ) + 1) / (12 * m)
  by_cases hh : ∃ x, a ≤ law.mass x
  · obtain ⟨x, hx⟩ := hh
    refine ⟨fun π => ⟨{x}, forward_singleton D π x⟩, ?_⟩
    simp only [flatMean_const, prob_eq_sum_mem, Finset.sum_singleton]
    exact hx
  push_neg at hh
  let S := (Finset.univ : Finset (Fin m)).filter (fun x => 1 / (2 * (m : ℝ)) ≤ law.mass x)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hS (x : Fin m) (hx : x ∈ S) : 1 / (2 * (m : ℝ)) ≤ law.mass x :=
    (Finset.mem_filter.mp hx).2
  have hmass : (1 / 2 : ℝ) ≤ ∑ x ∈ S, law.mass x := by
    have hsum := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin m)) (fun x => 1 / (2 * (m : ℝ)) ≤ law.mass x) law.mass
    rw [law.sum_one] at hsum
    have hcomp : (∑ x ∈ Finset.univ.filter (fun x => ¬ 1 / (2 * (m : ℝ)) ≤ law.mass x),
        law.mass x) ≤ 1 / 2 := calc
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬ 1 / (2 * (m : ℝ)) ≤ law.mass x),
            1 / (2 * (m : ℝ)) := Finset.sum_le_sum fun x hx =>
        (lt_of_not_ge (Finset.mem_filter.mp hx).2).le
      _ ≤ ∑ x : Fin m, 1 / (2 * (m : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intros
        positivity
      _ = _ := by
        simp
        field_simp
    change (∑ x ∈ S, law.mass x) + _ = 1 at hsum
    linarith only [hsum, hcomp]
  have hsa : (1 / 2 : ℝ) ≤ (S.card : ℝ) * a := calc
    _ ≤ ∑ x ∈ S, law.mass x := hmass
    _ ≤ ∑ _x ∈ S, a := Finset.sum_le_sum fun x _ => (hh x).le
    _ = _ := by simp [nsmul_eq_mul]
  have hsqrt : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 hmR
  have ha : a ≤ 1 / (2 * Real.sqrt m) := by
    dsimp [a]
    calc
      _ ≤ (2 * Real.sqrt m) / (12 * (m : ℝ)) :=
        div_le_div_of_nonneg_right (log_one_add_le_twice_sqrt m hmR.le) (by positivity)
      _ = 1 / (6 * Real.sqrt m) := by
        field_simp
        nlinarith only [Real.sq_sqrt hmR.le]
      _ ≤ _ := by
        gcongr
        linarith only [hsqrt]
  have hsize : Real.sqrt m ≤ S.card := by
    have h := hsa.trans (mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ S.card))
    rw [mul_one_div, le_div_iff₀ (by positivity : 0 < (2 * Real.sqrt m))] at h
    linarith only [h]
  let e := subsetEmbedding S
  let D' := pullDigraph D e
  choose R hR hRcard using fun ρ => exists_forwardMaximum D' id ρ
  let rule : ForwardRule D := fun π =>
    ⟨(R (restrictOrder e π)).map e, map_forward D e π _ (hR _)⟩
  refine ⟨rule, ?_⟩
  have hval (π : Equiv.Perm (Fin m)) :
      (1 / (2 * (m : ℝ))) * (forwardMaximum D' id (restrictOrder e π) : ℝ) ≤
          law.prob (fun x => x ∈ (rule π).val) := by
    rw [prob_eq_sum_mem, ← hRcard]
    change (1 / (2 * (m : ℝ))) * (R (restrictOrder e π)).card ≤
      ∑ i ∈ (R (restrictOrder e π)).map e, law.mass i
    rw [Finset.sum_map]
    calc
      _ = ∑ _i ∈ R (restrictOrder e π), 1 / (2 * (m : ℝ)) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hS _ (subsetEmbedding_mem S i)
  have havg := flatMean_mono hval
  have hmean : flatMean (fun π : Equiv.Perm (Fin m) =>
        (1 / (2 * (m : ℝ))) * (forwardMaximum D' id (restrictOrder e π) : ℝ)) =
      (1 / (2 * (m : ℝ))) * meanForwardSet D' id := by
    rw [flatMean_mul_left, flatMean_restrictOrder e (fun ρ => (forwardMaximum D' id ρ : ℝ))]
    rfl
  rw [hmean] at havg
  have hbound := mean_forward_tournament_log S.card D' (hD.pull e)
  have hlog := log_lower_from_sqrt (m : ℝ) (S.card : ℝ) hmR.le hsize
  apply le_trans _ havg
  apply le_trans _ (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (1 / (2 * (m : ℝ)))))
  dsimp [a]
  apply (div_le_iff₀ (by positivity : 0 < (12 * (m : ℝ)))).2
  convert (show Real.log ((m : ℝ) + 1) ≤ 2 * Real.log ((S.card : ℝ) + 1) by
    linarith only [hlog]) using 1
  field_simp
  <;> ring

end QuasiKernelBounds

/- QuasiKernelBounds.SamplerThinning -/
set_option autoImplicit false

namespace QuasiKernelBounds.FiniteLaw

variable {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]

/-- Retain a vertex from the original sample if its independent coin is true. -/
def thinned (selected : Ω → Finset V) (ω : (Σ _ : Ω, V → Bool)) : Finset V :=
  (selected ω.1).filter fun x => ω.2 x = true

theorem thinned_subset (selected : Ω → Finset V) (ω : (Σ _ : Ω, V → Bool)) :
    thinned selected ω ⊆ selected ω.1 :=
  Finset.filter_subset _ _

/-- The original outcome paired with an independent thinning draw. -/
def thinning (law : FiniteLaw Ω) (rate : V → ℝ)
    (hn : ∀ v, 0 ≤ rate v) (hu : ∀ v, rate v ≤ 1) :
    FiniteLaw (Σ _ : Ω, V → Bool) :=
  law.join fun _ => product (fun v => coin (rate v) (hn v) (hu v))

theorem prob_thinning_fst (law : FiniteLaw Ω) (rate : V → ℝ)
    (hn : ∀ v, 0 ≤ rate v) (hu : ∀ v, rate v ≤ 1) (event : Ω → Prop) :
    (law.thinning rate hn hu).prob (fun ω => event ω.1) = law.prob event := by
  classical
  unfold thinning
  rw [prob_join]
  simp only [prob]
  apply law.mean_congr
  intro ω _
  exact mean_const (product (fun v : V => coin (rate v) (hn v) (hu v))) (if event ω then 1 else 0)

theorem mean_thinning_fst (law : FiniteLaw Ω) (rate : V → ℝ)
    (hn : ∀ v, 0 ≤ rate v) (hu : ∀ v, rate v ≤ 1) (stat : Ω → ℝ) :
    (law.thinning rate hn hu).mean (fun ω => stat ω.1) = law.mean stat := by
  unfold thinning
  rw [mean_join]
  simp only [mean_const]

theorem prob_thinning_one (law : FiniteLaw Ω) (rate : V → ℝ)
    (hn : ∀ v, 0 ≤ rate v) (hu : ∀ v, rate v ≤ 1)
    (selected : Ω → Finset V) (x : V) (event : Ω → Prop) :
    (law.thinning rate hn hu).prob (fun ω => event ω.1 ∧ x ∈ thinned selected ω) =
      rate x * law.prob (fun ω => event ω ∧ x ∈ selected ω) := by
  classical
  unfold thinning
  rw [prob_join, prob, ← law.mean_mul_left]
  apply law.mean_congr
  intro ω _
  by_cases h : event ω ∧ x ∈ selected ω
  · have he : (fun b : V → Bool => event ω ∧ x ∈ thinned selected ⟨ω, b⟩) =
          (fun b : V → Bool => b x = true) := by
      funext b
      simp [thinned, h.1, h.2]
    rw [he, prob_product_one (fun v => coin (rate v) (hn v) (hu v)) x
      (fun b => b = true), prob_coin_true]
    simp [h]
  · have he : (fun b : V → Bool => event ω ∧ x ∈ thinned selected ⟨ω, b⟩) =
          (fun _ => False) := by
      funext b
      exact propext ⟨fun p => h ⟨p.1, thinned_subset _ _ p.2⟩, False.elim⟩
    rw [he, prob_false]
    simp [h]

theorem prob_thinning_two (law : FiniteLaw Ω) (rate : V → ℝ)
    (hn : ∀ v, 0 ≤ rate v) (hu : ∀ v, rate v ≤ 1)
    (selected : Ω → Finset V) {x y : V} (hxy : x ≠ y) (event : Ω → Prop) :
    (law.thinning rate hn hu).prob (fun ω => event ω.1 ∧ x ∈ thinned selected ω ∧ y ∈ thinned selected ω) =
      rate x * rate y * law.prob (fun ω => event ω ∧ x ∈ selected ω ∧ y ∈ selected ω) := by
  classical
  unfold thinning
  rw [prob_join, prob, ← law.mean_mul_left]
  apply law.mean_congr
  intro ω _
  by_cases h : event ω ∧ x ∈ selected ω ∧ y ∈ selected ω
  · have he : (fun b : V → Bool => event ω ∧ x ∈ thinned selected ⟨ω, b⟩ ∧
          y ∈ thinned selected ⟨ω, b⟩) =
          (fun b : V → Bool => b x = true ∧ b y = true) := by
      funext b
      simp [thinned, h.1, h.2.1, h.2.2]
    rw [he, prob_product_two (fun v => coin (rate v) (hn v) (hu v)) hxy
      (fun b => b = true) (fun b => b = true), prob_coin_true, prob_coin_true]
    simp [h]
  · have he : (fun b : V → Bool => event ω ∧ x ∈ thinned selected ⟨ω, b⟩ ∧
          y ∈ thinned selected ⟨ω, b⟩) = (fun _ => False) := by
      funext b
      exact propext ⟨fun p => h ⟨p.1, thinned_subset _ _ p.2.1, thinned_subset _ _ p.2.2⟩,
        False.elim⟩
    rw [he, prob_false]
    simp [h]

/-- Every event containing a positive-mass outcome has positive probability. -/
theorem mass_le_prob_of_mem (law : FiniteLaw Ω) (event : Ω → Prop)
    (ω : Ω) (hω : event ω) : law.mass ω ≤ law.prob event := by
  classical
  have h := Finset.single_le_sum (s := (Finset.univ : Finset Ω))
    (f := fun x => law.mass x * (if event x then (1 : ℝ) else 0))
    (fun i _ => mul_nonneg (law.nonneg i) (by split_ifs <;> norm_num)) (Finset.mem_univ ω)
  simpa only [hω, if_true, mul_one, prob, mean] using h

/-- Divide the desired marginal by a raw marginal, with the zero case
consistent with real division. -/
theorem ratio_mul_eq_of_le {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    0 ≤ q / p ∧ q / p ≤ 1 ∧ q / p * p = q := by
  by_cases h : p = 0
  · subst p
    have h' : q = 0 := le_antisymm hqp hq
    simp [h']
  · have hp : 0 < p := lt_of_le_of_ne (hq.trans hqp) (Ne.symm h)
    exact ⟨div_nonneg hq hp.le, (div_le_one hp).mpr hqp, div_mul_cancel₀ _ h⟩

end QuasiKernelBounds.FiniteLaw

/- QuasiKernelBounds.SamplerLocalForward -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

/-- The law of a forward set after a given order has been observed. -/
structure LocalForwardSample {m : ℕ} (D : Digraph (Fin m)) (rate : ℝ) where
  law : Equiv.Perm (Fin m) → FiniteLaw (Finset (Fin m))
  supported : ∀ π S, 0 < (law π).mass S → IsForward D id π S
  marginal : ∀ v, FiniteLaw.uniform.mean (fun π => (law π).prob (fun S => v ∈ S)) = rate

private noncomputable def completeTournament {m : ℕ} (D : Digraph (Fin m)) :
    Digraph (Fin m) where
  Arc x y := D.Arc x y ∨ (¬ D.Arc x y ∧ ¬ D.Arc y x ∧ x < y)
  loopless x := by simp [D.loopless]

private theorem completeTournament_isTournament {m : ℕ} (D : Digraph (Fin m))
    (hD : IsOriented D) : IsTournament (completeTournament D) := by
  refine ⟨?_, ?_⟩
  · rintro x y (h | ⟨h, hn, hxy⟩) (h' | ⟨h', hn', hyx⟩)
    · exact hD h h'
    · exact hn' h
    · exact hn h'
    · exact hxy.not_gt hyx
  · intro x y hxy
    by_cases h : D.Arc x y
    · exact Or.inl (Or.inl h)
    by_cases h' : D.Arc y x
    · exact Or.inr (Or.inl h')
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact Or.inl (Or.inr ⟨h, h', hlt⟩)
    · exact Or.inr (Or.inr ⟨h', h, hlt⟩)

private theorem tournament_ordered_sample {m : ℕ} (hm : 0 < m) (D : Digraph (Fin m))
    (hD : IsTournament D) (rate : ℝ) (hrate : 0 ≤ rate)
    (hbound : rate ≤ Real.log ((m : ℝ) + 1) / (12 * m)) :
    Nonempty (LocalForwardSample D rate) := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  letI : Nonempty (ForwardRule D) :=
    ⟨fun π => ⟨∅, by intro v w hv; exact (Finset.notMem_empty v hv).elim⟩⟩
  let u : FiniteLaw (Equiv.Perm (Fin m)) := FiniteLaw.uniform
  let a (v : Fin m) (r : ForwardRule D) : ℝ :=
    u.mean (fun π => if v ∈ (r π).val then 1 else 0)
  obtain ⟨p, hp⟩ := FiniteLaw.exists_mixed_response a rate (by
    intro w
    obtain ⟨r, hr⟩ := exists_weighted_forward_rule hm D hD w
    refine ⟨r, hbound.trans (hr.trans_eq ?_)⟩
    change flatMean (fun π => w.prob (fun v => v ∈ (r π).val)) = w.mean (fun v => a v r)
    change (∑ π : Equiv.Perm (Fin m), w.prob (fun v => v ∈ (r π).val)) /
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) = _
    rw [← FiniteLaw.uniform_mean]
    simp only [FiniteLaw.prob, a, u]
    calc
      _ = u.mean (fun π => w.mean (fun v => if v ∈ (r π).val then (1 : ℝ) else 0)) := by
        apply FiniteLaw.mean_congr
        intro π _
        apply FiniteLaw.mean_congr
        intro v _
        by_cases hv : v ∈ (r π).val <;> simp [hv]
      _ = _ := (w.mean_comm u (fun v π => if v ∈ (r π).val then (1 : ℝ) else 0)).symm)
  let raw (v : Fin m) := p.mean (a v)
  have hraw (v : Fin m) :
      FiniteLaw.uniform.mean (fun π => p.prob (fun r => v ∈ (r π).val)) = raw v := by
    simp only [FiniteLaw.prob, raw, a, u]
    calc
      _ = u.mean (fun π => p.mean (fun r => if v ∈ (r π).val then (1 : ℝ) else 0)) := by
        apply FiniteLaw.mean_congr
        intro π _
        apply FiniteLaw.mean_congr
        intro r _
        by_cases hv : v ∈ (r π).val <;> simp [hv]
      _ = _ := (p.mean_comm u (fun r π => if v ∈ (r π).val then (1 : ℝ) else 0)).symm
  let keep (v : Fin m) := rate / raw v
  have hk (v : Fin m) : 0 ≤ keep v ∧ keep v ≤ 1 ∧ keep v * raw v = rate :=
    FiniteLaw.ratio_mul_eq_of_le hrate (hp v)
  let picked (π : Equiv.Perm (Fin m)) (r : ForwardRule D) := (r π).val
  let base := p.thinning keep (fun v => (hk v).1) (fun v => (hk v).2.1)
  let law (π : Equiv.Perm (Fin m)) := base.map (FiniteLaw.thinned (picked π))
  refine ⟨⟨law, ?_, ?_⟩⟩
  · intro π S hpos
    by_contra hn
    have he : (law π).prob (fun S => ¬ IsForward D id π S) = 0 := by
      rw [FiniteLaw.prob_map]
      have hz (ω : (Σ _ : ForwardRule D, Fin m → Bool)) :
          IsForward D id π (FiniteLaw.thinned (picked π) ω) := by
        intro x y hx hy hxy
        exact (ω.1 π).property
          (FiniteLaw.thinned_subset _ _ hx) (FiniteLaw.thinned_subset _ _ hy) hxy
      rw [base.prob_congr (q := fun _ => False) (fun ω _ => by simp [hz ω])]
      exact FiniteLaw.prob_false _
    exact hpos.not_ge ((FiniteLaw.mass_le_prob_of_mem (law π) _ S hn).trans_eq he)
  · intro v
    have he (π : Equiv.Perm (Fin m)) : (law π).prob (fun S => v ∈ S) =
        keep v * p.prob (fun r => v ∈ (r π).val) := by
      rw [FiniteLaw.prob_map]
      simpa only [true_and] using
        p.prob_thinning_one keep (fun x => (hk x).1) (fun x => (hk x).2.1)
          (picked π) v (fun _ => True)
    simp_rw [he]
    rw [FiniteLaw.mean_mul_left, hraw]
    exact (hk v).2.2

/-- Uniformly random vertex orders support a random forward-set rule with
any common marginal up to the logarithmic tournament bound. -/
theorem exists_local_forward_sample {m : ℕ} (hm : 0 < m) (D : Digraph (Fin m))
    (hD : IsOriented D) (rate : ℝ) (hrate : 0 ≤ rate)
    (hbound : rate ≤ Real.log ((m : ℝ) + 1) / (12 * m)) :
    Nonempty (LocalForwardSample D rate) := by
  obtain ⟨sample⟩ := tournament_ordered_sample hm (completeTournament D)
    (completeTournament_isTournament D hD) rate hrate hbound
  refine ⟨⟨sample.law, ?_, sample.marginal⟩⟩
  intro π S hs x y hx hy hArc
  exact sample.supported π S hs hx hy (Or.inl hArc)

end QuasiKernelBounds

/- QuasiKernelBounds.SamplerBins -/
set_option autoImplicit false

namespace QuasiKernelBounds.FiniteLaw

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem prob_eq_mass (law : FiniteLaw V) (v : V) :
    law.prob (fun x => x = v) = law.mass v := by
  classical
  rw [prob, mean, Finset.sum_eq_single v]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- Choose an element of a finite set with the specified common point mass,
spending the remaining mass on no choice. -/
def chooseOption (S : Finset V) (w : ℝ) (hw : 0 ≤ w) (hS : (S.card : ℝ) * w ≤ 1) :
    FiniteLaw (Option V) where
  mass := fun x => match x with
    | none => 1 - (S.card : ℝ) * w
    | some v => if v ∈ S then w else 0
  nonneg := fun x => by
    cases x with
    | none => exact sub_nonneg.mpr hS
    | some v =>
      change 0 ≤ if v ∈ S then w else 0
      split_ifs <;> simp [hw]
  sum_one := by
    rw [Fintype.sum_option]
    change 1 - (S.card : ℝ) * w + (∑ v : V, if v ∈ S then w else 0) = 1
    rw [← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun v : V => v ∈ S) = S := by
      ext v
      simp
    rw [hfilter]
    simp [nsmul_eq_mul]

theorem prob_chooseOption_some (S : Finset V) (w : ℝ) (hw : 0 ≤ w)
    (hS : (S.card : ℝ) * w ≤ 1) (v : V) :
    (chooseOption S w hw hS).prob (fun x => x = some v) = if v ∈ S then w else 0 := by
  rw [prob_eq_mass]
  rfl

theorem prob_uniform_eq_left [Nonempty V] (a : V) :
    (uniform : FiniteLaw V).prob (fun x => a = x) = 1 / Fintype.card V := by
  rw [show (fun x : V => a = x) = (fun x => x = a) from
    funext fun x => propext eq_comm, prob_uniform_eq]

/-- The probability of agreement of two independent fair coordinates. -/
theorem prob_product_uniform_eq {I U : Type*} [Fintype I] [DecidableEq I]
    [Fintype U] [DecidableEq U] [Nonempty U] {i j : I} (hij : i ≠ j) :
    (product (fun _ : I => (uniform : FiniteLaw U))).prob (fun x => x i = x j) =
      1 / Fintype.card U := by
  classical
  let law := product (fun _ : I => (uniform : FiniteLaw U))
  have hfun (x : I → U) : (if x i = x j then (1 : ℝ) else 0) =
      ∑ a : U, if x i = a ∧ x j = a then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · by_cases he : x i = x j <;> simp [he, eq_comm]
    · intro b _ hb
      simp [ne_comm.mp hb]
    · simp
  calc
    law.prob (fun x => x i = x j) = ∑ a : U, law.prob (fun x => x i = a ∧ x j = a) := by
      simp only [prob]
      calc
        _ = law.mean (fun x => ∑ a : U, if x i = a ∧ x j = a then (1 : ℝ) else 0) := by
          apply mean_congr
          intro x _
          by_cases hx : x i = x j <;> simpa only [hx, if_true, if_false] using hfun x
        _ = _ := by
          rw [mean_finset_sum]
          apply Finset.sum_congr rfl
          intro a _
          apply mean_congr
          intro x _
          by_cases hx : x i = a ∧ x j = a <;> simp [hx]
    _ = ∑ _ : U, (1 / Fintype.card U : ℝ) * (1 / Fintype.card U) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [prob_product_two _ hij (fun b => b = a) (fun b => b = a), prob_uniform_eq]
    _ = _ := by simp [div_eq_mul_inv]

end QuasiKernelBounds.FiniteLaw

namespace QuasiKernelBounds

open FiniteLaw

/-- Independent bins of the classes and of the distinct labels. -/
abbrev ClassLabelBins (c k t : ℕ) := (Fin c → Fin t) × (Fin k → Fin t)

noncomputable def classLabelBinLaw (c k t : ℕ) (ht : 0 < t) :
    FiniteLaw (ClassLabelBins c k t) := by
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  exact tensor (product fun _ : Fin c => uniform) (product fun _ : Fin k => uniform)

theorem match_bin_prob {c k t : ℕ} (ht : 0 < t) (i : Fin c) (l : Fin k) :
    (classLabelBinLaw c k t ht).prob (fun x => x.1 i = x.2 l) = 1 / (t : ℝ) := by
  classical
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  unfold classLabelBinLaw
  rw [prob_tensor, ← mean_const (product (fun _ : Fin c => (uniform : FiniteLaw (Fin t)))) (1 / (t : ℝ))]
  apply mean_congr
  intro x _
  rw [prob_product_one _ l (fun b => x i = b), prob_uniform_eq_left, Fintype.card_fin]

theorem match_two_bins_prob {c k t : ℕ} (ht : 0 < t) (i j : Fin c) {l m : Fin k} (hlm : l ≠ m) :
    (classLabelBinLaw c k t ht).prob (fun x => x.1 i = x.2 l ∧ x.1 j = x.2 m) =
      (1 / (t : ℝ)) ^ 2 := by
  classical
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  unfold classLabelBinLaw
  rw [prob_tensor]
  calc
    _ = (product (fun _ : Fin c => (uniform : FiniteLaw (Fin t)))).mean
        (fun _ => (1 / (t : ℝ)) ^ 2) := by
      apply mean_congr
      intro x _
      rw [prob_product_two _ hlm (fun b => x i = b) (fun b => x j = b)]
      simp only [prob_uniform_eq_left, Fintype.card_fin, pow_two]
    _ = _ := mean_const _ _

theorem match_two_same_bin_prob {c k t : ℕ} (ht : 0 < t) {i j : Fin c}
    (hij : i ≠ j) {l m : Fin k} (hlm : l ≠ m) :
    (classLabelBinLaw c k t ht).prob
      (fun x => x.1 i = x.2 l ∧ x.1 j = x.2 m ∧ x.1 i = x.1 j) = (1 / (t : ℝ)) ^ 3 := by
  classical
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  unfold classLabelBinLaw
  rw [prob_tensor]
  let classLaw := product (fun _ : Fin c => (uniform : FiniteLaw (Fin t)))
  calc
    _ = classLaw.mean (fun x => (1 / (t : ℝ)) ^ 2 * (if x i = x j then 1 else 0)) := by
      apply mean_congr
      intro x _
      by_cases he : x i = x j
      · simp only [he, and_true, if_true, mul_one]
        rw [prob_product_two _ hlm (fun b => x j = b) (fun b => x j = b)]
        simp only [prob_uniform_eq_left, Fintype.card_fin, pow_two]
      · simp only [he, and_false, prob_false, if_false, mul_zero]
    _ = _ := by
      rw [mean_mul_left]
      have h : classLaw.prob (fun x => x i = x j) = 1 / (t : ℝ) := by
        rw [prob_product_uniform_eq hij, Fintype.card_fin]
      calc
        _ = (1 / (t : ℝ)) ^ 2 * classLaw.prob (fun x => x i = x j) := by
          congr 1
          simp only [prob]
          apply mean_congr
          intro x _
          by_cases hx : x i = x j <;> simp [hx]
        _ = _ := by rw [h]; ring

end QuasiKernelBounds

/- QuasiKernelBounds.SamplerCandidates -/
set_option autoImplicit false

namespace QuasiKernelBounds

open FiniteLaw
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Candidate sampling with one optional proposal per class and label. -/
structure CandidateProcess (n c k t : ℕ) where
  classOf : Fin n → Fin c
  label : Fin n → Fin k
  allowed : Fin n → Prop
  p : ℝ
  p_nonneg : 0 ≤ p
  bins_pos : 0 < t
  bucket_bound : ∀ u : Fin c × Fin k,
    (Nat.card {v : Fin n // (classOf v, label v) = u ∧ allowed v} : ℝ) * p ≤ 1

namespace CandidateProcess

variable {n c k t : ℕ} (P : CandidateProcess n c k t)

abbrev Outcome (n c k t : ℕ) :=
  ClassLabelBins c k t × ((Fin c × Fin k) → Option (Fin n))

def key (x : Fin n) : Fin c × Fin k := (P.classOf x, P.label x)

noncomputable def bucket (u : Fin c × Fin k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => P.key v = u ∧ P.allowed v

theorem mem_bucket (x : Fin n) (u : Fin c × Fin k) :
    x ∈ P.bucket u ↔ P.key x = u ∧ P.allowed x := by
  classical
  simp [bucket]

noncomputable def proposalLaw (u : Fin c × Fin k) : FiniteLaw (Option (Fin n)) :=
  chooseOption (P.bucket u) P.p P.p_nonneg <| by
    convert P.bucket_bound u using 2
    exact_mod_cast (Nat.card_eq_fintype_card (α := P.bucket u) |>.trans
      (Fintype.card_coe (P.bucket u))).symm.trans
        (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (by simp [mem_bucket, key])))

noncomputable def law : FiniteLaw (Outcome n c k t) :=
  tensor (classLabelBinLaw c k t P.bins_pos) (product P.proposalLaw)

def candidate (ω : Outcome n c k t) (x : Fin n) : Prop :=
  (ω.1.1 (P.classOf x) = ω.1.2 (P.label x)) ∧ ω.2 (P.key x) = some x

theorem proposal_prob (x : Fin n) :
    (P.proposalLaw (P.key x)).prob (fun a => a = some x) =
      if P.allowed x then P.p else 0 := by
  classical
  unfold proposalLaw
  rw [prob_chooseOption_some]
  simp [mem_bucket]

noncomputable def rate : ℝ := P.p / (t : ℝ)

theorem rate_nonneg : 0 ≤ P.rate := div_nonneg P.p_nonneg (by positivity)

theorem prob_candidate (x : Fin n) :
    P.law.prob (fun ω => P.candidate ω x) = if P.allowed x then P.rate else 0 := by
  classical
  simp only [law, candidate]
  calc
    _ = ((classLabelBinLaw c k t P.bins_pos).prob (fun ω => ω.1 (P.classOf x) = ω.2 (P.label x))) *
          ((product P.proposalLaw).prob (fun ω => ω (P.key x) = some x)) :=
      prob_tensor_and (classLabelBinLaw c k t P.bins_pos) (product P.proposalLaw) _ _
    _ = _ := by
      rw [match_bin_prob, prob_product_one _ (P.key x) (fun a => a = some x), proposal_prob]
      split_ifs <;> simp [rate, div_eq_mul_inv, mul_comm]

theorem prob_pair_distinct_label (x y : Fin n) (hxy : P.label x ≠ P.label y)
    (E : ClassLabelBins c k t → Prop) :
    P.law.prob (fun ω => E ω.1 ∧ P.candidate ω x ∧ P.candidate ω y) =
      (classLabelBinLaw c k t P.bins_pos).prob (fun ω =>
        E ω ∧ ω.1 (P.classOf x) = ω.2 (P.label x) ∧
          ω.1 (P.classOf y) = ω.2 (P.label y)) *
      (if P.allowed x then P.p else 0) * (if P.allowed y then P.p else 0) := by
  classical
  have hkey : P.key x ≠ P.key y := fun h => hxy (congrArg Prod.snd h)
  unfold law
  calc
    _ = ((classLabelBinLaw c k t P.bins_pos).prob (fun ω =>
          E ω ∧ ω.1 (P.classOf x) = ω.2 (P.label x) ∧
            ω.1 (P.classOf y) = ω.2 (P.label y))) * ((product P.proposalLaw).prob
        (fun ω => ω (P.key x) = some x ∧ ω (P.key y) = some y)) := by
      rw [← prob_tensor_and]
      apply prob_congr
      intro ω
      simp only [candidate]
      tauto
    _ = _ := by
      rw [prob_product_two _ hkey (fun a => a = some x) (fun a => a = some y),
        proposal_prob, proposal_prob]
      ring

theorem prob_candidate_pair_of_label (x y : Fin n) (hxy : P.label x ≠ P.label y) :
    P.law.prob (fun ω => P.candidate ω x ∧ P.candidate ω y) ≤ P.rate ^ 2 := by
  classical
  have h := P.prob_pair_distinct_label x y hxy (fun _ => True)
  simp only [true_and] at h
  rw [h, match_two_bins_prob _ _ _ hxy]
  by_cases hx : P.allowed x <;> by_cases hy : P.allowed y <;> simp [hx, hy, rate] <;>
    first | positivity | (apply le_of_eq; ring)

theorem prob_candidate_pair_same_bin (x y : Fin n) (hc : P.classOf x ≠ P.classOf y)
    (hl : P.label x ≠ P.label y) :
    P.law.prob (fun ω => ω.1.1 (P.classOf x) = ω.1.1 (P.classOf y) ∧
      P.candidate ω x ∧ P.candidate ω y) ≤ P.rate ^ 2 / (t : ℝ) := by
  classical
  rw [P.prob_pair_distinct_label x y hl (fun ω => ω.1 (P.classOf x) = ω.1 (P.classOf y))]
  have h : (fun ω : ClassLabelBins c k t =>
      ω.1 (P.classOf x) = ω.1 (P.classOf y) ∧
      ω.1 (P.classOf x) = ω.2 (P.label x) ∧ ω.1 (P.classOf y) = ω.2 (P.label y)) =
      (fun ω => ω.1 (P.classOf x) = ω.2 (P.label x) ∧ ω.1 (P.classOf y) = ω.2 (P.label y) ∧
        ω.1 (P.classOf x) = ω.1 (P.classOf y)) := funext fun _ => propext (by tauto)
  rw [h, match_two_same_bin_prob _ hc hl]
  by_cases hx : P.allowed x <;> by_cases hy : P.allowed y <;>
    simp [hx, hy, rate] <;> first | positivity | (apply le_of_eq; ring)

theorem prob_candidate_pair_of_class (x y : Fin n) (hxy : x ≠ y)
    (hc : P.classOf x = P.classOf y) :
    P.law.prob (fun ω => P.candidate ω x ∧ P.candidate ω y) ≤ P.rate ^ 2 := by
  by_cases hl : P.label x = P.label y
  · have hk : P.key x = P.key y := Prod.ext hc hl
    have he : (fun ω => P.candidate ω x ∧ P.candidate ω y) =
        (fun _ => False) := funext fun ω => propext <| by
      refine ⟨fun h => hxy ?_, False.elim⟩
      have h₁ := (h.1).2
      have h₂ := (h.2).2
      rw [hk, h₂] at h₁
      exact (Option.some.inj h₁).symm
    rw [he, prob_false]
    positivity
  · exact P.prob_candidate_pair_of_label x y hl

noncomputable def candidates (ω : Outcome n c k t) (i : Fin c) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => P.classOf x = i ∧ P.candidate ω x

theorem mem_candidates (ω : Outcome n c k t) (i : Fin c) (x : Fin n) :
    x ∈ P.candidates ω i ↔ P.classOf x = i ∧ P.candidate ω x := by
  classical
  simp [candidates]

noncomputable def survivors (cap : ℕ) (ω : Outcome n c k t) (i : Fin c) : Finset (Fin n) :=
  if (P.candidates ω i).card ≤ cap then P.candidates ω i else ∅

theorem mem_survivors (cap : ℕ) (ω : Outcome n c k t) (i : Fin c) (x : Fin n) :
    x ∈ P.survivors cap ω i ↔
      (P.candidates ω i).card ≤ cap ∧ P.classOf x = i ∧ P.candidate ω x := by
  unfold survivors
  split_ifs <;> simp [mem_candidates, *]

theorem survivors_card (cap : ℕ) (ω : Outcome n c k t) (i : Fin c) :
    (P.survivors cap ω i).card ≤ cap := by
  unfold survivors
  split_ifs <;> simp [*]

theorem survivors_label_injective (cap : ℕ) (ω : Outcome n c k t) (i : Fin c) :
    Set.InjOn P.label (P.survivors cap ω i) := by
  intro x hx y hy hl
  have h₁ := (P.mem_survivors cap ω i x).mp hx
  have h₂ := (P.mem_survivors cap ω i y).mp hy
  have hk : P.key x = P.key y := Prod.ext (h₁.2.1.trans h₂.2.1.symm) hl
  exact Option.some.inj (h₁.2.2.2.symm.trans (hk ▸ h₂.2.2.2))

end CandidateProcess
end QuasiKernelBounds

/- QuasiKernelBounds.SamplerTrim -/
set_option autoImplicit false

namespace QuasiKernelBounds

open FiniteLaw
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace CandidateProcess

variable {n c k t : ℕ} (P : CandidateProcess n c k t)

private noncomputable def classVertices (i : Fin c) : Finset (Fin n) :=
  Finset.univ.filter fun v => P.classOf v = i

/-- An indicator-weighted count charges every member of the candidate's class
to its joint candidate probability. -/
private theorem mean_candidate_count (x : Fin n) :
    P.law.mean (fun ω => if P.candidate ω x then
      ((P.candidates ω (P.classOf x)).card : ℝ) else 0) =
      ∑ y ∈ P.classVertices (P.classOf x),
        P.law.prob (fun ω => P.candidate ω x ∧ P.candidate ω y) := by
  classical
  calc
    _ = P.law.mean (fun ω => ∑ y ∈ P.classVertices (P.classOf x),
        if P.candidate ω x ∧ P.candidate ω y then (1 : ℝ) else 0) := by
      apply mean_congr
      intro ω _
      by_cases h : P.candidate ω x
      · simp only [h, true_and, if_true, ← Finset.sum_filter]
        have hs : (P.classVertices (P.classOf x)).filter (P.candidate ω) =
            P.candidates ω (P.classOf x) := by
          ext y
          simp [classVertices, mem_candidates]
        simp [hs]
      · simp [h]
    _ = _ := by
      rw [mean_finset_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [prob]
      apply mean_congr
      intro ω _
      by_cases h : P.candidate ω x ∧ P.candidate ω y <;> simp [h]

private theorem mean_candidate_count_le (x : Fin n) {D : ℕ}
    (hD : (P.classVertices (P.classOf x)).card ≤ D) :
    P.law.mean (fun ω => if P.candidate ω x then
      ((P.candidates ω (P.classOf x)).card : ℝ) else 0) ≤ P.rate * (1 + D * P.rate) := by
  classical
  rw [P.mean_candidate_count x]
  let A := P.classVertices (P.classOf x)
  have hx : x ∈ A := by simp [A, classVertices]
  rw [← Finset.sum_erase_add _ _ hx]
  have hb : (∑ y ∈ A.erase x, P.law.prob (fun ω => P.candidate ω x ∧ P.candidate ω y)) ≤
      ∑ _y ∈ A.erase x, P.rate ^ 2 := by
    apply Finset.sum_le_sum
    intro y hy
    have h' := Finset.mem_erase.mp hy
    apply P.prob_candidate_pair_of_class x y h'.1.symm
    simpa only [A, classVertices, Finset.mem_filter, Finset.mem_univ, true_and, eq_comm] using h'.2
  have hsingle : P.law.prob (fun ω => P.candidate ω x ∧ P.candidate ω x) ≤ P.rate := by
    simp only [and_self, P.prob_candidate]
    split_ifs <;> simp [P.rate_nonneg]
  apply (add_le_add hb hsingle).trans
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((A.erase x).card : ℝ) ≤ D := by
    exact_mod_cast (Finset.card_le_card (Finset.erase_subset x A)).trans hD
  have hmul := mul_le_mul_of_nonneg_right hcard (sq_nonneg P.rate)
  nlinarith only [hmul]

private theorem candidate_partition (x : Fin n) (cap : ℕ) :
    P.law.prob (fun ω => x ∈ P.survivors cap ω (P.classOf x)) +
        P.law.prob (fun ω => P.candidate ω x ∧ cap < (P.candidates ω (P.classOf x)).card) =
      P.law.prob (fun ω => P.candidate ω x) := by
  classical
  simp only [prob, ← mean_add]
  apply mean_congr
  intro ω _
  by_cases h : P.candidate ω x
  · by_cases hcap : (P.candidates ω (P.classOf x)).card ≤ cap
    · simp [P.mem_survivors, h, hcap, not_lt_of_ge hcap]
    · simp [P.mem_survivors, h, hcap, lt_of_not_ge hcap]
  · simp [P.mem_survivors, h]

/-- A Markov bound on the loss from imposing the class size cap. -/
theorem prob_survives_ge (x : Fin n) (hx : P.allowed x) {D cap : ℕ} (hcap : 0 < cap)
    (hD : (Finset.univ.filter fun v => P.classOf v = P.classOf x).card ≤ D)
    {beta : ℝ} (hsize : 1 + D * P.rate ≤ beta * (cap : ℝ)) :
    (1 - beta) * P.rate ≤ P.law.prob (fun ω => x ∈ P.survivors cap ω (P.classOf x)) := by
  classical
  let f (ω : Outcome n c k t) : ℝ :=
    if P.candidate ω x then (P.candidates ω (P.classOf x)).card else 0
  have hf (ω : Outcome n c k t) : 0 ≤ f ω := by unfold f; positivity
  have hcapr : (0 : ℝ) < cap := by positivity
  have hloss :
      P.law.prob (fun ω => P.candidate ω x ∧ cap < (P.candidates ω (P.classOf x)).card) ≤
        beta * P.rate := calc
    _ ≤ P.law.prob (fun ω => (cap : ℝ) ≤ f ω) := by
      apply prob_mono
      intro ω hω
      simp only [f, hω.1, if_true]
      exact_mod_cast hω.2.le
    _ ≤ P.law.mean f / cap := P.law.prob_markov hf hcapr
    _ ≤ beta * P.rate := by
      apply (div_le_iff₀ hcapr).2
      apply (P.mean_candidate_count_le x hD).trans
      calc
        _ ≤ P.rate * (beta * (cap : ℝ)) := mul_le_mul_of_nonneg_left hsize P.rate_nonneg
        _ = _ := by ring
  have hs := P.candidate_partition x cap
  rw [P.prob_candidate x, if_pos hx] at hs
  linarith

end CandidateProcess

end QuasiKernelBounds

/- QuasiKernelBounds.SamplerProductMean -/
set_option autoImplicit false

namespace QuasiKernelBounds.FiniteLaw

open scoped BigOperators

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

/-- The mean of a product of independent coordinate statistics. -/
theorem mean_product (law : I → FiniteLaw X) (f : I → X → ℝ) :
    (product law).mean (fun x => ∏ i : I, f i (x i)) = ∏ i : I, (law i).mean (f i) := by
  simp_rw [mean, Fintype.prod_sum, product]
  apply Finset.sum_congr rfl
  intro x _
  exact (Finset.prod_mul_distrib).symm

theorem mean_product_one (law : I → FiniteLaw X) (i : I) (f : X → ℝ) :
    (product law).mean (fun x => f (x i)) = (law i).mean f := by
  let e (j : I) (x : X) : ℝ := if j = i then f x else 1
  have h (x : I → X) : f (x i) = ∏ j : I, e j (x j) := by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [e, hj]) (by simp)]
    simp [e]
  simp only [funext h, mean_product]
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [e, hj]) (by simp)]
  simp [e]

theorem mean_product_two (law : I → FiniteLaw X) {i j : I} (hij : i ≠ j) (f g : X → ℝ) :
    (product law).mean (fun x => f (x i) * g (x j)) = (law i).mean f * (law j).mean g := by
  let e (r : I) (x : X) : ℝ := if r = i then f x else if r = j then g x else 1
  have hsub : ({i, j} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
  have hrest (r : I) (hr : r ∉ ({i,j} : Finset I)) : r ≠ i ∧ r ≠ j := by simpa using hr
  have h (x : I → X) : f (x i) * g (x j) = ∏ r : I, e r (x r) := by
    rw [← Finset.prod_subset hsub (fun r _ hr => by simp [e, (hrest r hr).1, (hrest r hr).2])]
    simp [e, hij, hij.symm]
  simp only [funext h, mean_product]
  rw [← Finset.prod_subset hsub (fun r _ hr => by simp [e, (hrest r hr).1, (hrest r hr).2])]
  simp [e, hij, hij.symm]

end QuasiKernelBounds.FiniteLaw

/- QuasiKernelBounds.SamplerLabelOrder -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission FiniteLaw
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Forward sampling in a prescribed set whose labels are distinct. -/
structure LabelOrderedSample {n k : ℕ} (D : Digraph (Fin n)) (label : Fin n → Fin k)
    (S : Finset (Fin n)) (rate : ℝ) where
  law : Equiv.Perm (Fin k) → FiniteLaw (Finset (Fin n))
  supported : ∀ π A, 0 < (law π).mass A → A ⊆ S ∧ IsForward D label π A
  marginal : ∀ x, uniform.mean (fun π => (law π).prob (fun A => x ∈ A)) =
    if x ∈ S then rate else 0

theorem exists_label_ordered_sample {n k : ℕ} (D : Digraph (Fin n)) (hD : IsOriented D)
    (label : Fin n → Fin k) (S : Finset (Fin n)) (hS : Set.InjOn label S) (rate : ℝ)
    (hrate : 0 ≤ rate)
    (hbound : 0 < S.card → rate ≤ Real.log ((S.card : ℝ) + 1) / (12 * (S.card : ℝ))) :
    Nonempty (LabelOrderedSample D label S rate) := by
  classical
  by_cases he : S = ∅
  · subst S
    let emptyLaw : FiniteLaw (Finset (Fin n)) := (uniform : FiniteLaw Unit).map (fun _ => ∅)
    refine ⟨⟨fun _ => emptyLaw, ?_, ?_⟩⟩
    · intro π A hA
      have heA : A = ∅ := by
        by_contra hne
        have hz : emptyLaw.prob (fun T => T ≠ ∅) = 0 := by
          rw [prob_map]
          simp only [ne_self_iff_false, prob_false]
        exact hA.not_ge ((mass_le_prob_of_mem emptyLaw _ A hne).trans_eq hz)
      subst A
      refine ⟨Finset.Subset.rfl, ?_⟩
      intro x y hx
      exact (Finset.notMem_empty x hx).elim
    · intro x
      simp only [emptyLaw, prob_map, Finset.notMem_empty, prob_false, mean_const, if_false]
  have hp : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  let e₀ : Fin S.card ≃ S :=
    (Fintype.equivOfCardEq (by simp : Fintype.card (Fin S.card) = Fintype.card S))
  let e : Fin S.card ↪ Fin n := e₀.toEmbedding.trans (Function.Embedding.subtype _)
  let f : Fin S.card ↪ Fin k := ⟨label ∘ e, fun i j h => e.injective <|
    hS (e₀ i).property (e₀ j).property h⟩
  let G := pullDigraph D e
  have hG : IsOriented G := by intro i j hij hji; exact hD hij hji
  obtain ⟨Q⟩ := exists_local_forward_sample hp G hG rate hrate (hbound hp)
  let L (π : Equiv.Perm (Fin k)) :=
    (Q.law (restrictOrder f π)).map (Finset.map e)
  refine ⟨⟨L, ?_, ?_⟩⟩
  · intro π A hA
    have hpred : ∃ B, 0 < (Q.law (restrictOrder f π)).mass B ∧ B.map e = A := by
      by_contra hn
      have hz : (L π).prob (fun T => T = A) = 0 := by
        rw [prob_map]
        rw [← prob_false (Q.law (restrictOrder f π))]
        apply prob_congr
        intro B hB
        exact ⟨fun hEq => hn ⟨B,hB,hEq⟩, False.elim⟩
      have hh := mass_le_prob_of_mem (L π) (fun T => T = A) A rfl
      linarith
    obtain ⟨B,hB,rfl⟩ := hpred
    refine ⟨?_, ?_⟩
    · intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
      exact (e₀ i).property
    · intro v w hv hw hArc
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hw
      exact (restrictOrder_lt_iff f π i j).1 (Q.supported _ _ hB hi hj hArc)
  · intro x
    by_cases hx : x ∈ S
    · obtain ⟨i,hi⟩ : ∃ i, e i = x :=
        ⟨e₀.symm ⟨x,hx⟩, by simp [e]⟩
      subst x
      have hiS : e i ∈ S := (e₀ i).property
      simp only [hiS, if_true, L, prob_map, Finset.mem_map', FiniteLaw.uniform_mean]
      change flatMean (fun π => (Q.law (restrictOrder f π)).prob (fun A => i ∈ A)) = rate
      rw [flatMean_restrictOrder f (fun π => (Q.law π).prob (fun A => i ∈ A))]
      simpa only [FiniteLaw.uniform_mean, flatMean] using Q.marginal i
    · simp only [hx, if_false, L, prob_map]
      calc
        _ = uniform.mean (fun _ : Equiv.Perm (Fin k) => (0 : ℝ)) := by
          apply mean_congr
          intro π _
          rw [← prob_false (Q.law (restrictOrder f π))]
          apply prob_congr
          intro A _
          refine ⟨?_, False.elim⟩
          intro h
          obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
          exact hx (e₀ i).property
        _ = _ := mean_const _ _

end QuasiKernelBounds

/- QuasiKernelBounds.SamplerLow -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission FiniteLaw
attribute [local instance] Classical.propDecidable

/-- The local forward sampler after proposing and capping candidates. -/
structure LowProcess {n c k t : ℕ} (P : CandidateProcess n c k t) (D : Digraph (Fin n))
    (cap : ℕ) (rate : ℝ) where
  samples : ∀ ω i, LabelOrderedSample D P.label (P.survivors cap ω i) rate

namespace LowProcess

variable {n c k t : ℕ} {P : CandidateProcess n c k t} {D : Digraph (Fin n)}
  {cap : ℕ} {rate : ℝ} (L : LowProcess P D cap rate)

abbrev FineDraw (k t : ℕ) := (Fin k ⊕ Fin t) → Equiv.Perm (Fin k)
abbrev ClassDraw (n c : ℕ) := Fin c → Finset (Fin n)

abbrev Outcome (n c k t : ℕ) :=
  Σ _ : CandidateProcess.Outcome n c k t, Σ _ : FineDraw k t, ClassDraw n c

noncomputable def fineLaw (k t : ℕ) : FiniteLaw (FineDraw k t) :=
  product fun _ : Fin k ⊕ Fin t => uniform

noncomputable def classDrawLaw (ω : CandidateProcess.Outcome n c k t)
    (fine : FineDraw k t) : FiniteLaw (ClassDraw n c) :=
  product fun i => (L.samples ω i).law (fine (Sum.inr (ω.1.1 i)))

noncomputable def condLaw (ω : CandidateProcess.Outcome n c k t) :
    FiniteLaw (Σ _ : FineDraw k t, ClassDraw n c) :=
  (fineLaw k t).join (L.classDrawLaw ω)

noncomputable def law : FiniteLaw (Outcome n c k t) :=
  P.law.join L.condLaw

omit L in
def picked (ω : Outcome n c k t) (x : Fin n) : Prop := x ∈ ω.2.2 (P.classOf x)

theorem local_support (ω : CandidateProcess.Outcome n c k t) (fine : FineDraw k t)
    (A : ClassDraw n c) (hmass : 0 < (L.classDrawLaw ω fine).mass A) (i : Fin c) :
    A i ⊆ P.survivors cap ω i ∧
      IsForward D P.label (fine (Sum.inr (ω.1.1 i))) (A i) := by
  have hpos : 0 < ((L.samples ω i).law (fine (Sum.inr (ω.1.1 i)))).mass (A i) := by
    apply hmass.trans_le
    calc
      _ ≤ (L.classDrawLaw ω fine).prob (fun B => B i = A i) :=
        mass_le_prob_of_mem _ _ A rfl
      _ = _ := by
        unfold classDrawLaw
        rw [prob_product_one _ i (fun B => B = A i), prob_eq_mass]
  exact (L.samples ω i).supported _ _ hpos

theorem law_positive (ω : Outcome n c k t) (hω : 0 < L.law.mass ω) :
    0 < P.law.mass ω.1 ∧ 0 < (L.classDrawLaw ω.1 ω.2.1).mass ω.2.2 := by
  change 0 < P.law.mass ω.1 *
    ((fineLaw k t).mass ω.2.1 * (L.classDrawLaw ω.1 ω.2.1).mass ω.2.2) at hω
  exact ⟨pos_of_mul_pos_left hω ((L.condLaw ω.1).nonneg _),
    pos_of_mul_pos_right (pos_of_mul_pos_right hω (P.law.nonneg _)) ((fineLaw k t).nonneg _)⟩

theorem candidate_allowed (ω : CandidateProcess.Outcome n c k t) (x : Fin n)
    (hω : 0 < P.law.mass ω) (hx : P.candidate ω x) : P.allowed x := by
  have h := hω.trans_le (P.law.mass_le_prob_of_mem (fun ω => P.candidate ω x) ω hx)
  rw [P.prob_candidate] at h
  split_ifs at h with ha
  · exact ha
  · exact (lt_irrefl 0 h).elim

theorem picked_support (ω : Outcome n c k t) (hω : 0 < L.law.mass ω)
    {x : Fin n} (hx : picked (P := P) ω x) :
    P.candidate ω.1 x ∧ P.allowed x := by
  have hpos := L.law_positive ω hω
  have hs := (L.local_support ω.1 ω.2.1 ω.2.2 hpos.2 (P.classOf x)).1 hx
  have hcan := ((P.mem_survivors cap ω.1 _ x).1 hs).2.2
  exact ⟨hcan, candidate_allowed _ _ hpos.1 hcan⟩

theorem cond_prob_picked (ω : CandidateProcess.Outcome n c k t) (x : Fin n) :
    (L.condLaw ω).prob (fun a => picked (P := P) ⟨ω,a⟩ x) =
      if x ∈ P.survivors cap ω (P.classOf x) then rate else 0 := by
  unfold condLaw
  rw [prob_join]
  change (fineLaw k t).mean (fun fine => (L.classDrawLaw ω fine).prob
    (fun A => x ∈ A (P.classOf x))) = _
  simp only [classDrawLaw]
  rw [show (fun fine : FineDraw k t => (product fun i =>
          (L.samples ω i).law (fine (Sum.inr (ω.1.1 i)))).prob (fun A => x ∈ A (P.classOf x))) =
      (fun fine => ((L.samples ω (P.classOf x)).law
        (fine (Sum.inr (ω.1.1 (P.classOf x))))).prob (fun S => x ∈ S)) from
    funext fun fine => prob_product_one _ _ (fun S => x ∈ S)]
  unfold fineLaw
  rw [mean_product_one (fun _ : Fin k ⊕ Fin t => (uniform : FiniteLaw (Equiv.Perm (Fin k))))
    (Sum.inr (ω.1.1 (P.classOf x)))
    (fun π => ((L.samples ω (P.classOf x)).law π).prob (fun S => x ∈ S))]
  exact (L.samples ω (P.classOf x)).marginal x

theorem prob_picked (x : Fin n) :
    L.law.prob (fun ω => picked (P := P) ω x) =
      rate * P.law.prob (fun ω => x ∈ P.survivors cap ω (P.classOf x)) := by
  rw [law, prob_join]
  conv => rhs; rw [prob, ← mean_mul_left]
  apply mean_congr
  intro ω _
  rw [L.cond_prob_picked]
  split_ifs <;> simp [*]

theorem cond_prob_pair_diff_bin (ω : CandidateProcess.Outcome n c k t) (x y : Fin n)
    (hb : ω.1.1 (P.classOf x) ≠ ω.1.1 (P.classOf y)) :
    (L.condLaw ω).prob (fun a => picked (P := P) ⟨ω,a⟩ x ∧ picked (P := P) ⟨ω,a⟩ y) =
      (if x ∈ P.survivors cap ω (P.classOf x) then rate else 0) *
        (if y ∈ P.survivors cap ω (P.classOf y) then rate else 0) := by
  have hc : P.classOf x ≠ P.classOf y := fun h => hb (congrArg ω.1.1 h)
  have ht : (Sum.inr (ω.1.1 (P.classOf x)) : Fin k ⊕ Fin t) ≠
      Sum.inr (ω.1.1 (P.classOf y)) := fun h => hb (Sum.inr.inj h)
  unfold condLaw
  rw [prob_join]
  change (fineLaw k t).mean (fun fine => (L.classDrawLaw ω fine).prob
    (fun A => x ∈ A (P.classOf x) ∧ y ∈ A (P.classOf y))) = _
  let fx (π : Equiv.Perm (Fin k)) := ((L.samples ω (P.classOf x)).law π).prob (fun S => x ∈ S)
  let fy (π : Equiv.Perm (Fin k)) := ((L.samples ω (P.classOf y)).law π).prob (fun S => y ∈ S)
  calc
    _ = (fineLaw k t).mean (fun fine =>
        fx (fine (Sum.inr (ω.1.1 (P.classOf x)))) * fy (fine (Sum.inr (ω.1.1 (P.classOf y))))) := by
      apply mean_congr
      intro fine _
      unfold classDrawLaw
      exact prob_product_two _ hc (fun S => x ∈ S) (fun S => y ∈ S)
    _ = _ := by
      rw [fineLaw, mean_product_two _ ht fx fy]
      exact congrArg₂ (· * ·) ((L.samples ω (P.classOf x)).marginal x)
        ((L.samples ω (P.classOf y)).marginal y)

/-- Conditional pairs in the same bin need only the candidate-pair bound. -/
theorem cond_prob_pair_le (ω : CandidateProcess.Outcome n c k t) (x y : Fin n) :
    (L.condLaw ω).prob (fun a => picked (P := P) ⟨ω,a⟩ x ∧ picked (P := P) ⟨ω,a⟩ y) ≤
      if P.candidate ω x ∧ P.candidate ω y then 1 else 0 := by
  split_ifs with hc
  · exact prob_le_one _ _
  · apply le_of_eq
    rw [← prob_false (L.condLaw ω)]
    apply prob_congr
    intro a ha
    have hp : 0 < (L.classDrawLaw ω a.1).mass a.2 :=
      pos_of_mul_pos_right ha ((fineLaw k t).nonneg _)
    have h₁ := (L.local_support ω a.1 a.2 hp (P.classOf x)).1
    have h₂ := (L.local_support ω a.1 a.2 hp (P.classOf y)).1
    exact ⟨fun h => hc ⟨((P.mem_survivors cap ω _ x).1 (h₁ h.1)).2.2,
      ((P.mem_survivors cap ω _ y).1 (h₂ h.2)).2.2⟩, False.elim⟩

theorem prob_picked_pair_same_bin (x y : Fin n) (hc : P.classOf x ≠ P.classOf y)
    (hl : P.label x ≠ P.label y) :
    L.law.prob (fun ω => ω.1.1.1 (P.classOf x) = ω.1.1.1 (P.classOf y) ∧
      picked (P := P) ω x ∧ picked (P := P) ω y) ≤ P.rate ^ 2 / (t : ℝ) := by
  refine le_trans ?_ (P.prob_candidate_pair_same_bin x y hc hl)
  rw [law, prob_join]
  conv => rhs; rw [prob]
  apply mean_mono
  intro ω
  by_cases hb : ω.1.1 (P.classOf x) = ω.1.1 (P.classOf y)
  · have hp := L.cond_prob_pair_le ω x y
    by_cases hcand : P.candidate ω x ∧ P.candidate ω y <;> simpa [hb, hcand] using hp
  · simp [hb]

theorem prob_picked_pair (x y : Fin n) (hc : P.classOf x ≠ P.classOf y) (hl : P.label x ≠ P.label y) :
    L.law.prob (fun ω => picked (P := P) ω x ∧ picked (P := P) ω y) ≤
      P.rate ^ 2 * rate ^ 2 + P.rate ^ 2 / (t : ℝ) := by
  let event (ω : CandidateProcess.Outcome n c k t) := P.candidate ω x ∧ P.candidate ω y
  let same (ω : CandidateProcess.Outcome n c k t) := ω.1.1 (P.classOf x) = ω.1.1 (P.classOf y)
  have hbnd :
      L.law.prob (fun ω => picked (P := P) ω x ∧ picked (P := P) ω y) ≤
        rate ^ 2 * P.law.prob event + P.law.prob (fun ω => same ω ∧ event ω) := by
    rw [law, prob_join]
    simp only [prob]
    rw [← mean_mul_left, ← mean_add]
    apply mean_mono
    intro ω
    by_cases hb : same ω
    · have hp := L.cond_prob_pair_le ω x y
      by_cases he : event ω <;>
        simp only [event, same, prob, he, hb, true_and, if_true, if_false, mul_one, mul_zero,
          add_zero] at hp ⊢
      · exact hp.trans (le_add_of_nonneg_left (sq_nonneg rate))
      · exact hp
    · have hx := L.cond_prob_pair_diff_bin ω x y hb
      by_cases h₁ : x ∈ P.survivors cap ω (P.classOf x) <;>
        by_cases h₂ : y ∈ P.survivors cap ω (P.classOf y)
      · have he : event ω := ⟨((P.mem_survivors cap ω _ x).1 h₁).2.2,
          ((P.mem_survivors cap ω _ y).1 h₂).2.2⟩
        simpa only [h₁, h₂, he, hb, prob, if_true, false_and, if_false, mul_one, add_zero,
          pow_two] using hx.le
      all_goals
        have hzero : (L.condLaw ω).prob (fun a =>
            picked (P := P) ⟨ω,a⟩ x ∧ picked (P := P) ⟨ω,a⟩ y) = 0 := by
          simpa [h₁, h₂] using hx
        simp only [prob] at hzero
        simp only [hzero, hb, false_and, if_false, add_zero]
        split_ifs <;> positivity
  apply hbnd.trans
  rw [mul_comm (P.rate ^ 2) (rate ^ 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (P.prob_candidate_pair_of_label x y hl)
    (sq_nonneg rate)) (P.prob_candidate_pair_same_bin x y hc hl)

noncomputable def ofBounds (P : CandidateProcess n c k t) (D : Digraph (Fin n))
    (hD : IsOriented D) (cap : ℕ) (rate : ℝ) (hrate : 0 ≤ rate)
    (hbound : ∀ m : ℕ, 0 < m → m ≤ cap → rate ≤ Real.log (1 + (m : ℝ)) / (12 * (m : ℝ))) :
    LowProcess P D cap rate where
  samples ω i := (exists_label_ordered_sample D hD P.label (P.survivors cap ω i)
    (P.survivors_label_injective cap ω i) rate hrate (fun h => by
      simpa only [add_comm (1 : ℝ)] using hbound _ h (P.survivors_card cap ω i))).some

end LowProcess
end QuasiKernelBounds

/- QuasiKernelBounds.SamplerParameters -/
set_option autoImplicit false

namespace QuasiKernelBounds

noncomputable def samplerExponent : ℝ := 400000

/-- Numerical parameters for sampling with independent, disjoint local bins. -/
structure SamplerParameters (T eta xi : ℝ) (D : ℕ) where
  beta : ℝ
  eps : ℝ
  lambda : ℝ
  proposal : ℝ
  K : ℕ
  cap : ℕ
  bins : ℕ
  beta_eq : beta = eta / 100
  beta_pos : 0 < beta
  beta_le : beta ≤ 1 / 100
  K_pos : 0 < K
  bins_pos : 0 < bins
  lambda_pos : 0 < lambda
  lambda_upper : ∀ m : ℕ, 0 < m → m ≤ cap →
    lambda ≤ Real.log (1 + (m : ℝ)) / (12 * (m : ℝ))
  eps_pos : 0 < eps
  proposal_pos : 0 < proposal
  proposal_le : proposal ≤ 1
  candidate_rate : proposal / (bins : ℝ) = (K : ℝ) / (D : ℝ)
  collision_eq : eps * (D : ℝ) * proposal = beta / 100
  cap_bound : (K : ℝ) + 2 ≤ beta * (cap : ℝ) / 2
  heavy_bound : 4 * (T / (D : ℝ)) ≤ eps
  raw_bound : 4 * (T / (D : ℝ)) ≤ (1 - beta) * ((K : ℝ) / (D : ℝ)) * lambda
  pair_bound : (1 + 1 / ((bins : ℝ) * lambda^2)) / (1 - beta)^2 ≤ 1 + eta
  same_bound : 1 / ((bins : ℝ) * lambda^2 * (1 - beta)^2) ≤ xi

private theorem log_ratio_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (1 + y) / y ≤ Real.log (1 + x) / x := by
  have hy := hx.trans_le hxy
  let t := x / y
  have ht : 0 ≤ t := div_nonneg hx.le hy.le
  have ht₁ : t ≤ 1 := (div_le_one hy).mpr hxy
  have hty : t * y = x := div_mul_cancel₀ _ hy.ne'
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 + y : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
    (show (1 : ℝ) ∈ Set.Ioi 0 from by norm_num) ht (sub_nonneg.mpr ht₁)
    (show t + (1-t) = 1 by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hlog
  have harg : t * (1 + y) + (1 - t) * 1 = 1 + x := by
    nlinarith only [hty]
  rw [harg] at hlog
  apply (div_le_div_iff₀ hy hx).mpr
  have hmul := mul_le_mul_of_nonneg_right hlog hy.le
  rwa [show t * Real.log (1 + y) * y = Real.log (1 + y) * x by
    rw [mul_comm t, mul_assoc, hty]] at hmul

private theorem sampler_pair_estimates {beta xi z : ℝ}
    (hb : 0 < beta) (hb₁ : beta ≤ 1/100) (hxi : 0 < xi)
    (hzβ : 100 * beta⁻¹ ≤ z) (hzξ : 100 * xi⁻¹ ≤ z) :
    (1 + 1/z) / (1-beta)^2 ≤ 1 + 100*beta ∧
      1/(z*(1-beta)^2) ≤ xi := by
  have hz : 0 < z := (show 0 < 100 * beta⁻¹ by positivity).trans_le hzβ
  have hbGap : 0 < 1-beta := by linarith
  have hzβ' : 1/z ≤ beta/100 := by
    have hm := mul_le_mul_of_nonneg_right hzβ hb.le
    rw [mul_assoc, inv_mul_cancel₀ hb.ne', mul_one] at hm
    apply (div_le_iff₀ hz).mpr
    linarith only [hm]
  have hzξ' : 1/z ≤ xi/100 := by
    have hm := mul_le_mul_of_nonneg_right hzξ hxi.le
    rw [mul_assoc, inv_mul_cancel₀ hxi.ne', mul_one] at hm
    apply (div_le_iff₀ hz).mpr
    linarith only [hm]
  have hinv : 1/(1-beta)^2 ≤ 1+3*beta := by
    apply (div_le_iff₀ (sq_pos_of_pos hbGap)).mpr
    have h₁ : 0 ≤ beta * (1-5*beta) :=
      mul_nonneg hb.le (by linarith)
    have h₂ : 0 ≤ beta^3 := by positivity
    nlinarith only [h₁,h₂]
  have hprod := mul_le_mul (show 1+1/z ≤ 1+beta/100 by linarith only [hzβ']) hinv
    (by positivity : 0 ≤ 1/(1-beta)^2) (by positivity : 0 ≤ 1+beta/100)
  have hprod' := mul_le_mul hzξ' hinv
    (by positivity : 0 ≤ 1/(1-beta)^2) (by positivity : 0 ≤ xi/100)
  constructor
  · rw [div_eq_mul_one_div]
    refine hprod.trans ?_
    have hbSq := mul_le_mul_of_nonneg_left hb₁ hb.le
    nlinarith only [hb.le,hbSq]
  · rw [show (1 : ℝ) / (z*(1-beta)^2) = (1/z)*(1/(1-beta)^2) by simp only [one_div, mul_inv_rev, mul_comm]]
    refine hprod'.trans ?_
    have hbx := mul_le_mul_of_nonneg_right hb₁ hxi.le
    nlinarith only [hxi.le,hbx]

/-- Fixed numerical bounds for the sampler, with a quadratic exponential threshold. -/
theorem sampler_parameters {T eta xi : ℝ} {D : ℕ}
    (hT : 1 ≤ T) (heta : 0 < eta) (heta₁ : eta ≤ 1) (hxi : 0 < xi) (_hxi₁ : xi ≤ 1)
    (hD : Real.exp (samplerExponent * (1 + T + eta⁻¹ + xi⁻¹)^2) ≤ (D : ℝ)) :
    Nonempty (SamplerParameters T eta xi D) := by
  let β : ℝ := eta / 100
  let X : ℝ := 1 + T + eta⁻¹ + xi⁻¹
  let E : ℝ := 1000 * (T+1) / β
  let R : ℕ := ⌈8 / β⌉₊
  let K : ℕ := ⌈Real.exp E⌉₊
  let cap := R*K
  let lam : ℝ := 8*(T+1)/(K:ℝ)
  let f : ℝ := 100*(β⁻¹+xi⁻¹)/lam^2
  let bins : ℕ := ⌈f⌉₊
  let ε : ℝ := β/(100*(K:ℝ)*(bins:ℝ))
  let p : ℝ := (K:ℝ)*(bins:ℝ)/(D:ℝ)
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hβ : 0 < β := by positivity
  have hβ₁ : β ≤ 1/100 := div_le_div_of_nonneg_right heta₁ (by norm_num)
  have hβinv : β⁻¹ = 100 * eta⁻¹ := by unfold β; field_simp
  have hx₁ : 1 ≤ X := by unfold X; linarith [show 0 ≤ eta⁻¹ by positivity, show 0 ≤ xi⁻¹ by positivity]
  have hx : 0 < X := zero_lt_one.trans_le hx₁
  have hTₓ : T + 1 ≤ X := by
    unfold X
    have he : 0 ≤ eta⁻¹ := by positivity
    have hξ : 0 ≤ xi⁻¹ := by positivity
    linarith
  have hηₓ : eta⁻¹ ≤ X := by
    unfold X
    have hξ : 0 ≤ xi⁻¹ := by positivity
    linarith
  have hξₓ : xi⁻¹ ≤ X := by
    unfold X
    have he : 0 ≤ eta⁻¹ := by positivity
    linarith
  have hE : 0 < E := by positivity
  have hEₓ : E ≤ 100000 * X^2 := by
    have hmul := mul_le_mul hTₓ hηₓ (by positivity : 0 ≤ eta⁻¹) hx.le
    rw [show E = 100000*(T+1)*eta⁻¹ by unfold E; rw [div_eq_mul_inv,hβinv]; ring]
    nlinarith only [hmul]
  have hRlower : 8/β ≤ (R:ℝ) := Nat.le_ceil _
  have hRupper : (R:ℝ) ≤ 9/β := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 8/β by positivity)
    change (R:ℝ) < 8/β+1 at hh
    have hβaux : (1:ℝ) ≤ 1/β := (le_div_iff₀ hβ).mpr (by linarith only [hβ₁])
    calc
      (R:ℝ) ≤ 8/β+1 := hh.le
      _ ≤ 8/β+1/β := add_le_add_right hβaux _
      _ = 9/β := by ring
  have hR₁ : (1:ℝ) ≤ (R:ℝ) := ((le_div_iff₀ hβ).mpr (by linarith only [hβ₁])).trans hRlower
  have hKlower : Real.exp E ≤ (K:ℝ) := Nat.le_ceil _
  have hExp₁ : 1 ≤ Real.exp E := Real.one_le_exp hE.le
  have hK₁ : (1:ℝ) ≤ (K:ℝ) := hExp₁.trans hKlower
  have hK : 0 < (K:ℝ) := zero_lt_one.trans_le hK₁
  have hKupper : (K:ℝ) ≤ 2*Real.exp E := by
    have hh := Nat.ceil_lt_add_one (Real.exp_nonneg E)
    change (K:ℝ) < Real.exp E + 1 at hh
    linarith only [hh,hExp₁]
  have hlam : 0 < lam := by positivity
  have hlaminv : lam⁻¹ ≤ (K:ℝ) := by
    have heq : lam⁻¹ = (K:ℝ)/(8*(T+1)) := by unfold lam; field_simp
    rw [heq]
    exact div_le_self hK.le (by linarith only [hT])
  have hlamsq : (lam^2)⁻¹ ≤ (K:ℝ)^2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hlaminv 2
  have hf : 0 < f := by positivity
  have hfupper : f ≤ 10100 * X * (K:ℝ)^2 := by
    have hsum : β⁻¹ + xi⁻¹ ≤ 101*X := by rw [hβinv]; linarith only [hηₓ,hξₓ]
    have hmul := mul_le_mul hsum hlamsq (by positivity : 0 ≤ (lam^2)⁻¹)
      (show 0 ≤ 101*X by positivity)
    unfold f
    rw [div_eq_mul_inv]
    nlinarith only [hmul]
  have hflower : f ≤ (bins:ℝ) := Nat.le_ceil _
  have hb : 0 < (bins:ℝ) := hf.trans_le hflower
  have hbupper : (bins:ℝ) ≤ 20000 * X * (K:ℝ)^2 := by
    have hh := Nat.ceil_lt_add_one hf.le
    change (bins:ℝ) < f+1 at hh
    have haux : 1 ≤ X*(K:ℝ)^2 := by
      simpa only [one_mul] using mul_le_mul hx₁ (one_le_pow₀ hK₁)
        (zero_le_one : (0:ℝ) ≤ 1) hx.le
    nlinarith only [hh,hfupper,haux]
  have hε : 0 < ε := by positivity
  have hDp : 0 < (D:ℝ) := (Real.exp_pos _).trans_le hD
  have hp : 0 < p := by positivity
  have hSize : 4*T/ε ≤ (D:ℝ) := by
    have hcoef : 400*T*β⁻¹ ≤ 40000*X^2 := by
      have htₓ : T ≤ X := by linarith only [hTₓ]
      have hm := mul_le_mul htₓ hηₓ (by positivity : 0 ≤ eta⁻¹) hx.le
      rw [hβinv]
      nlinarith only [hm]
    have hnum : (6400000000:ℝ) ≤ Real.exp 34 := by
      have htwo : (2:ℝ) ≤ Real.exp 1 := by
        exact (by norm_num : (2:ℝ) = 1 + 1) ▸ Real.add_one_le_exp (1:ℝ)
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) htwo 34
      rw [← Real.exp_nat_mul] at hh
      norm_num at hh ⊢
      linarith only [hh]
    have hXexp : X^3 ≤ Real.exp (3*X) := by
      have hx' := Real.add_one_le_exp X
      have hh := pow_le_pow_left₀ hx.le (show X ≤ Real.exp X by linarith only [hx']) 3
      simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using hh
    have hKexp : (K:ℝ)^3 ≤ 8*Real.exp (3*E) := by
      have hh := pow_le_pow_left₀ hK.le hKupper 3
      rw [mul_pow, ← Real.exp_nat_mul] at hh
      norm_num at hh ⊢
      exact hh
    have hXsq : X ≤ X^2 := by nlinarith only [mul_le_mul_of_nonneg_left hx₁ hx.le]
    have hXsq₁ : 1 ≤ X^2 := hx₁.trans hXsq
    calc
      4*T/ε = (400*T*β⁻¹)*((K:ℝ)*(bins:ℝ)) := by unfold ε; field_simp; ring
      _ ≤ (40000*X^2)*((K:ℝ)*(bins:ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ (40000*X^2)*((K:ℝ)*(20000*X*(K:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbupper hK.le) (by positivity)
      _ = 800000000 * X^3 * (K:ℝ)^3 := by ring
      _ ≤ 800000000 * X^3 * (8*Real.exp (3*E)) :=
        mul_le_mul_of_nonneg_left hKexp (by positivity)
      _ = 6400000000 * X^3 * Real.exp (3*E) := by ring
      _ ≤ Real.exp 34 * Real.exp (3*X) * Real.exp (3*E) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hnum hXexp (by positivity) (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = Real.exp (34+3*X+3*E) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (samplerExponent * X^2) := by
        apply Real.exp_le_exp.mpr
        unfold samplerExponent
        nlinarith only [hEₓ,hXsq,hXsq₁]
      _ ≤ (D:ℝ) := hD
  have hp₁ : p ≤ 1 := by
    have hKb : (K:ℝ)*(bins:ℝ) ≤ 4*T/ε := by
      have hcoef : (1:ℝ) ≤ 400*T*β⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ hβ).mpr (by linarith only [hT,hβ₁])
      have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (K:ℝ)*(bins:ℝ) by positivity)
      rw [one_mul, show (400*T*β⁻¹)*((K:ℝ)*(bins:ℝ)) = 4*T/ε by unfold ε; field_simp; ring] at hm
      exact hm
    exact (div_le_one hDp).mpr (hKb.trans hSize)
  have hCap₁ : (K:ℝ) ≤ (cap:ℝ) := by
    change (K:ℝ) ≤ (↑(R*K):ℝ)
    rw [Nat.cast_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hR₁ hK.le
  have hCap : 0 < (cap:ℝ) := hK.trans_le hCap₁
  have hlamCap : lam * (12*(cap:ℝ)) ≤ Real.log (1+(cap:ℝ)) := by
    have hlog : E ≤ Real.log (1+(cap:ℝ)) := by
      rw [← Real.log_exp E]
      exact Real.log_le_log (Real.exp_pos _) (by linarith only [hCap₁,hKlower])
    have hmul := mul_le_mul_of_nonneg_left hRupper (show 0 ≤ 96*(T+1) by positivity)
    calc
      _ = 96*(T+1)*(R:ℝ) := by
        simp only [lam,cap,Nat.cast_mul]
        field_simp
        ring
      _ ≤ 96*(T+1)*(9/β) := hmul
      _ ≤ E := by
        have hh : 0 ≤ (T+1)/β := by positivity
        unfold E
        linarith only [show 96*(T+1)*(9/β) = 864*((T+1)/β) by ring,
          show 1000*(T+1)/β = 1000*((T+1)/β) by ring, hh]
      _ ≤ _ := hlog
  have hz : 100*(β⁻¹+xi⁻¹) ≤ (bins:ℝ)*lam^2 :=
    (div_le_iff₀ (sq_pos_of_pos hlam)).mp hflower
  have hzβ : 100*β⁻¹ ≤ (bins:ℝ)*lam^2 := by
    have h := show 0 ≤ xi⁻¹ by positivity
    linarith only [hz,h]
  have hzξ : 100*xi⁻¹ ≤ (bins:ℝ)*lam^2 := by
    have h := show 0 ≤ β⁻¹ by positivity
    linarith only [hz,h]
  obtain ⟨hpair,hsame⟩ := sampler_pair_estimates hβ hβ₁ hxi hzβ hzξ
  refine ⟨⟨β,ε,lam,p,K,cap,bins,rfl,hβ,hβ₁,by exact_mod_cast hK,by exact_mod_cast hb,hlam,
    ?_,hε,hp,hp₁,?_,?_,?_,?_,?_,?_,hsame⟩⟩
  · intro m hm hmc
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have hmc' : (m:ℝ) ≤ (cap:ℝ) := by exact_mod_cast hmc
    have hh := log_ratio_antitone hm' hmc'
    have hcap' := (le_div_iff₀ (by positivity : 0 < 12*(cap:ℝ))).mpr hlamCap
    calc
      lam ≤ Real.log (1+(cap:ℝ))/(12*(cap:ℝ)) := hcap'
      _ = (Real.log (1+(cap:ℝ))/(cap:ℝ))/12 := by ring
      _ ≤ (Real.log (1+(m:ℝ))/(m:ℝ))/12 :=
        div_le_div_of_nonneg_right hh (by norm_num)
      _ = _ := by ring
  · unfold p
    field_simp
  · unfold ε p
    field_simp
  · have hm := mul_le_mul_of_nonneg_right hRlower (show 0 ≤ β*(K:ℝ)/2 by positivity)
    have hdiv : 8/β*(β*(K:ℝ)/2) = 4*(K:ℝ) := by field_simp; ring
    rw [hdiv] at hm
    change (K:ℝ)+2 ≤ β*(↑(R*K):ℝ)/2
    rw [Nat.cast_mul]
    nlinarith only [hm,hK₁]
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ hDp).mpr ((div_le_iff₀ hε).mp hSize |>.trans_eq (mul_comm _ _))
  · have hh : 4*T ≤ (1-β)*8*(T+1) := by
      have hm := mul_le_mul_of_nonneg_right hβ₁ (show 0 ≤ T+1 by positivity)
      nlinarith only [hm,hT]
    have hd := div_le_div_of_nonneg_right hh hDp.le
    convert hd using 1 <;> (try unfold lam) <;> field_simp <;> ring
  · have heq : 100*β = eta := by unfold β; ring
    simpa only [heq] using hpair

end QuasiKernelBounds

/- QuasiKernelBounds.SamplerHeavy -/
set_option autoImplicit false

namespace QuasiKernelBounds

open FiniteLaw

/-- A fair binary tag for each class and for each label. -/
abbrev ClassLabelTags (c k : ℕ) := (Fin c → Bool) × (Fin k → Bool)

noncomputable def classLabelTagLaw (c k : ℕ) : FiniteLaw (ClassLabelTags c k) :=
  tensor (product fun _ : Fin c => uniform) (product fun _ : Fin k => uniform)

/-- Heavy vertices use the true tags and light vertices use the false tags. -/
noncomputable def tagMatch {n c k : ℕ} (classOf : Fin n → Fin c) (label : Fin n → Fin k)
    (high : Fin n → Prop) (τ : ClassLabelTags c k) (x : Fin n) : Prop := by
  classical
  exact τ.1 (classOf x) = (if high x then true else false) ∧
    τ.2 (label x) = (if high x then true else false)

theorem prob_tagMatch {n c k : ℕ} (classOf : Fin n → Fin c) (label : Fin n → Fin k)
    (high : Fin n → Prop) (x : Fin n) :
    (classLabelTagLaw c k).prob (fun τ => tagMatch classOf label high τ x) = 1/4 := by
  classical
  let v : Bool := if high x then true else false
  let row := product fun _ : Fin c => (uniform : FiniteLaw Bool)
  let col := product fun _ : Fin k => (uniform : FiniteLaw Bool)
  let a (f : Fin c → Bool) := f (classOf x) = v
  let b (f : Fin k → Bool) := f (label x) = v
  calc
    _ = row.prob a * col.prob b := prob_tensor_and row col a b
    _ = _ := by
      have hunif : (uniform : FiniteLaw Bool).prob (· = v) = 1/2 := by
        rw [prob_uniform_eq]
        norm_num
      have hrow : row.prob a = 1/2 :=
        (prob_product_one (fun _ : Fin c => uniform) (classOf x) (· = v)).trans hunif
      have hcol : col.prob b = 1/2 :=
        (prob_product_one (fun _ : Fin k => uniform) (label x) (· = v)).trans hunif
      rw [hrow,hcol]
      norm_num

theorem prob_tagMatch_pair {n c k : ℕ} (classOf : Fin n → Fin c) (label : Fin n → Fin k)
    (high : Fin n → Prop) (x y : Fin n) (hc : classOf x ≠ classOf y)
    (hl : label x ≠ label y) :
    (classLabelTagLaw c k).prob
      (fun τ => tagMatch classOf label high τ x ∧ tagMatch classOf label high τ y) = 1/16 := by
  classical
  let tx : Bool := if high x then true else false
  let ty : Bool := if high y then true else false
  have heq : (fun τ : ClassLabelTags c k =>
        tagMatch classOf label high τ x ∧ tagMatch classOf label high τ y) =
      (fun τ => (τ.1 (classOf x) = tx ∧ τ.1 (classOf y) = ty) ∧
        (τ.2 (label x) = tx ∧ τ.2 (label y) = ty)) := by
    funext τ
    apply propext
    change (_ ∧ _) ∧ (_ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
    tauto
  rw [heq]
  let row := product fun _ : Fin c => (uniform : FiniteLaw Bool)
  let col := product fun _ : Fin k => (uniform : FiniteLaw Bool)
  let a (f : Fin c → Bool) := f (classOf x) = tx ∧ f (classOf y) = ty
  let b (f : Fin k → Bool) := f (label x) = tx ∧ f (label y) = ty
  calc
    _ = row.prob a * col.prob b := prob_tensor_and row col a b
    _ = _ := by
      have hunif (v : Bool) : (uniform : FiniteLaw Bool).prob (· = v) = 1/2 := by
        rw [prob_uniform_eq]
        norm_num
      have hrow : row.prob a = 1/2 * (1/2) := by
        exact (prob_product_two (fun _ : Fin c => uniform) hc (· = tx) (· = ty)).trans
          (congrArg₂ (· * ·) (hunif tx) (hunif ty))
      have hcol : col.prob b = 1/2 * (1/2) := by
        exact (prob_product_two (fun _ : Fin k => uniform) hl (· = tx) (· = ty)).trans
          (congrArg₂ (· * ·) (hunif tx) (hunif ty))
      rw [hrow,hcol]
      norm_num

/-- Choose at most one heavy label independently in each class. -/
structure HeavyProcess (n c k : ℕ) where
  classOf : Fin n → Fin c
  label : Fin n → Fin k
  eps : ℝ
  D : ℕ
  eps_nonneg : 0 ≤ eps
  D_pos : 0 < D
  class_bound : ∀ i : Fin c, (Finset.univ.filter fun x => classOf x = i).card ≤ D

namespace HeavyProcess

variable {n c k : ℕ} (P : HeavyProcess n c k)

noncomputable def fiber (i : Fin c) (l : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun x => P.classOf x = i ∧ P.label x = l)

def high (x : Fin n) : Prop :=
  P.eps * (P.D : ℝ) ≤ ((P.fiber (P.classOf x) (P.label x)).card : ℝ)

private noncomputable def heavyLabels (i : Fin c) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun l => P.eps * (P.D : ℝ) ≤ ((P.fiber i l).card : ℝ))

private theorem mem_heavyLabels (i : Fin c) (l : Fin k) :
    l ∈ P.heavyLabels i ↔ P.eps * (P.D : ℝ) ≤ ((P.fiber i l).card : ℝ) := by
  classical
  simp [heavyLabels]

private theorem heavy_weight_le (i : Fin c) :
    ((P.heavyLabels i).card : ℝ) * P.eps ≤ 1 := by
  classical
  let Z := Finset.univ.filter (fun x => P.classOf x = i)
  have hf (l : Fin k) : Z.filter (fun x => P.label x = l) = P.fiber i l := by
    ext x
    simp [Z, fiber]
  have hnat : ∑ l ∈ P.heavyLabels i, (P.fiber i l).card ≤ P.D := by
    simp_rw [← hf]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact (Finset.card_filter_le _ _).trans (P.class_bound i)
  have hsum : ∑ l ∈ P.heavyLabels i, ((P.fiber i l).card : ℝ) ≤ (P.D : ℝ) := by
    exact_mod_cast hnat
  have hD : 0 < (P.D : ℝ) := by exact_mod_cast P.D_pos
  have hmul :
      ((P.heavyLabels i).card : ℝ) * P.eps * (P.D : ℝ) ≤ (P.D : ℝ) := by
    calc
      _ = ∑ _ ∈ P.heavyLabels i, P.eps * (P.D : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := (Finset.sum_le_sum fun l hl => (P.mem_heavyLabels i l).mp hl).trans hsum
  apply (mul_le_mul_iff_of_pos_right hD).mp
  simpa only [one_mul] using hmul

noncomputable def law (_τ : ClassLabelTags c k) : FiniteLaw (Fin c → Option (Fin k)) :=
  product fun i => chooseOption (P.heavyLabels i) P.eps P.eps_nonneg (P.heavy_weight_le i)

def selected (τ : ClassLabelTags c k) (ω : Fin c → Option (Fin k)) (x : Fin n) : Prop :=
  P.high x ∧ tagMatch P.classOf P.label P.high τ x ∧ ω (P.classOf x) = some (P.label x)

theorem selected_tagMatch {τ : ClassLabelTags c k} {ω : Fin c → Option (Fin k)}
    {x : Fin n} (hx : P.selected τ ω x) : tagMatch P.classOf P.label P.high τ x := hx.2.1

theorem selected_high {τ : ClassLabelTags c k} {ω : Fin c → Option (Fin k)}
    {x : Fin n} (hx : P.selected τ ω x) : P.high x := hx.1

theorem selected_same_label {τ : ClassLabelTags c k} {ω : Fin c → Option (Fin k)}
    {x y : Fin n} (hx : P.selected τ ω x) (hy : P.selected τ ω y)
    (hxy : P.classOf x = P.classOf y) : P.label x = P.label y := by
  apply Option.some.inj
  rw [← hx.2.2, ← hy.2.2, hxy]

private def selectedAt (τ : ClassLabelTags c k) (x : Fin n) (l : Option (Fin k)) : Prop :=
  P.high x ∧ tagMatch P.classOf P.label P.high τ x ∧ l = some (P.label x)

open scoped Classical in
theorem prob_selected (τ : ClassLabelTags c k) (x : Fin n) :
    (P.law τ).prob (fun ω => P.selected τ ω x) =
      if P.high x ∧ tagMatch P.classOf P.label P.high τ x then P.eps else 0 := by
  classical
  unfold law
  rw [show (fun ω : Fin c → Option (Fin k) => P.selected τ ω x) =
      (fun ω => P.selectedAt τ x (ω (P.classOf x))) from rfl, prob_product_one]
  by_cases hx : P.high x ∧ tagMatch P.classOf P.label P.high τ x
  · rw [if_pos hx]
    have hf : P.selectedAt τ x = fun l => l = some (P.label x) := by
      funext l
      apply propext
      simp [selectedAt,hx.1,hx.2]
    rw [hf]
    rw [prob_chooseOption_some, if_pos ((P.mem_heavyLabels _ _).mpr hx.1)]
  · rw [if_neg hx]
    have hf : P.selectedAt τ x = fun _ => False := by
      funext l
      apply propext
      exact ⟨fun h => hx ⟨h.1,h.2.1⟩,False.elim⟩
    rw [hf, prob_false]

theorem prob_selected_pair (τ : ClassLabelTags c k) {x y : Fin n}
    (hxy : P.classOf x ≠ P.classOf y) :
    (P.law τ).prob (fun ω => P.selected τ ω x ∧ P.selected τ ω y) =
      (P.law τ).prob (fun ω => P.selected τ ω x) *
        (P.law τ).prob (fun ω => P.selected τ ω y) := by
  let row := fun i => chooseOption (P.heavyLabels i) P.eps P.eps_nonneg (P.heavy_weight_le i)
  change (product row).prob (fun ω =>
      P.selectedAt τ x (ω (P.classOf x)) ∧ P.selectedAt τ y (ω (P.classOf y))) =
    (product row).prob (fun ω => P.selectedAt τ x (ω (P.classOf x))) *
      (product row).prob (fun ω => P.selectedAt τ y (ω (P.classOf y)))
  exact (prob_product_two row hxy (P.selectedAt τ x) (P.selectedAt τ y)).trans
    (congrArg₂ (· * ·) (prob_product_one row (P.classOf x) (P.selectedAt τ x)).symm
      (prob_product_one row (P.classOf y) (P.selectedAt τ y)).symm)

end HeavyProcess
end QuasiKernelBounds

/- QuasiKernelBounds.SamplerSetup -/
set_option autoImplicit false

namespace QuasiKernelBounds

/-- Specialize the heavy-vertex process to the input classes and numerical parameters. -/
noncomputable def mkHeavyProcess {n c k Dmax : ℕ} {T eta xi : ℝ}
    (classOf : Fin n → Fin c) (label : Fin n → Fin k)
    (hclass : ∀ i, Fintype.card {v // classOf v = i} ≤ Dmax)
    (P : SamplerParameters T eta xi Dmax) : HeavyProcess n c k where
  classOf := classOf
  label := label
  eps := P.eps
  D := Dmax
  eps_nonneg := P.eps_pos.le
  D_pos := by
    by_contra! h
    have hz : Dmax = 0 := by omega
    have hbins : (0 : ℝ) < P.bins := by exact_mod_cast P.bins_pos
    have h := P.candidate_rate
    simp only [hz, Nat.cast_zero, div_zero] at h
    exact (div_pos P.proposal_pos hbins).ne' h
  class_bound i := by
    let S := Finset.univ.filter fun x => classOf x = i
    let f : S → {v // classOf v = i} := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
    have hf : Function.Injective f := fun x y h => Subtype.ext
      (congrArg (fun v : {v // classOf v = i} => v.val) h)
    exact ((Fintype.card_coe S).symm.trans_le (Fintype.card_le_of_injective f hf)).trans (hclass i)

private lemma low_bucket_bound {n c k : ℕ} {T eta xi : ℝ}
    (H : HeavyProcess n c k) (P : SamplerParameters T eta xi H.D)
    (τ : ClassLabelTags c k) (hHEps : H.eps = P.eps) (u : Fin c × Fin k) :
    (Nat.card {v : Fin n // (H.classOf v, H.label v) = u ∧
      (¬H.high v ∧ tagMatch H.classOf H.label H.high τ v)} : ℝ) * P.proposal ≤ 1 := by
  classical
  let Y := {v : Fin n // (H.classOf v, H.label v) = u ∧
    (¬H.high v ∧ tagMatch H.classOf H.label H.high τ v)}
  change (Nat.card Y : ℝ)*P.proposal ≤ 1
  rcases isEmpty_or_nonempty Y with hE | hY
  · letI := hE
    simp [Nat.card_eq_fintype_card]
  · obtain ⟨x⟩ := hY
    let S := H.fiber (H.classOf x.val) (H.label x.val)
    let f : Y → S := fun y => ⟨y.val, by
      have he : (H.classOf y.val, H.label y.val) = (H.classOf x.val, H.label x.val) :=
        y.property.1.trans x.property.1.symm
      simp only [S, HeavyProcess.fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩⟩
    have hf : Function.Injective f := fun _ _ h => Subtype.ext
      (congrArg (fun v : S => (v : Fin n)) h)
    have hcard : Nat.card Y ≤ S.card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe S]
      exact Fintype.card_le_of_injective f hf
    have hcard' : (Nat.card Y : ℝ) ≤ S.card := by exact_mod_cast hcard
    have hS : ((S.card : ℕ) : ℝ) < H.eps * (H.D : ℝ) :=
      lt_of_not_ge x.property.2.1
    have hmul := mul_le_mul_of_nonneg_right (hcard'.trans hS.le) P.proposal_pos.le
    rw [hHEps] at hmul
    have hb := P.beta_le
    linarith only [hmul,hb,P.collision_eq]

/-- The proposal distribution restricted to the light vertices with matching tags. -/
noncomputable def lowCandidates {n c k : ℕ} {T eta xi : ℝ}
    (H : HeavyProcess n c k) (P : SamplerParameters T eta xi H.D)
    (τ : ClassLabelTags c k) (hHEps : H.eps = P.eps) : CandidateProcess n c k P.bins where
  classOf := H.classOf
  label := H.label
  allowed x := ¬H.high x ∧ tagMatch H.classOf H.label H.high τ x
  p := P.proposal
  p_nonneg := P.proposal_pos.le
  bins_pos := P.bins_pos
  bucket_bound := low_bucket_bound H P τ hHEps

lemma lowCandidate_rate {n c k : ℕ} {T eta xi : ℝ} (H : HeavyProcess n c k)
    (P : SamplerParameters T eta xi H.D) (τ : ClassLabelTags c k) (hHEps : H.eps = P.eps) :
    (lowCandidates H P τ hHEps).rate = (P.K : ℝ)/(H.D : ℝ) :=
  P.candidate_rate

lemma lowCandidate_cap_pos {n c k : ℕ} {T eta xi : ℝ} (H : HeavyProcess n c k)
    (P : SamplerParameters T eta xi H.D) : 0 < P.cap := by
  by_contra! h
  have hz : P.cap = 0 := by omega
  have hh := P.cap_bound
  have hk : 0 ≤ (P.K : ℝ) := Nat.cast_nonneg _
  simp only [hz, Nat.cast_zero, mul_zero, zero_div] at hh
  linarith only [hh,hk]

lemma lowCandidate_markov_size {n c k : ℕ} {T eta xi : ℝ} (H : HeavyProcess n c k)
    (P : SamplerParameters T eta xi H.D) (τ : ClassLabelTags c k) (hHEps : H.eps = P.eps) :
    1+(H.D : ℝ)*(lowCandidates H P τ hHEps).rate ≤ P.beta*(P.cap : ℝ) := by
  rw [lowCandidate_rate H P τ hHEps]
  have hD : (H.D : ℝ) ≠ 0 := by exact_mod_cast H.D_pos.ne'
  rw [mul_comm (H.D : ℝ), div_mul_cancel₀ _ hD]
  have hb := P.cap_bound
  have hk : 0 ≤ (P.K : ℝ) := Nat.cast_nonneg _
  linarith only [hb,hk]

end QuasiKernelBounds

/- QuasiKernelBounds.SamplerUniform -/
set_option autoImplicit false

namespace QuasiKernelBounds.SamplerUniform

open FiniteLaw

abbrev Block (k t : ℕ) := Fin k ⊕ Fin t

def blockId {k t : ℕ} (tag : Fin k → Bool) (bin : Fin k → Fin t) (a : Fin k) :
    Block k t :=
  if tag a then Sum.inl a else Sum.inr (bin a)

/-- Represent a block by its least label. -/
def compress {k : ℕ} {B : Type} [DecidableEq B] (id : Fin k → B) (a : Fin k) : Fin k :=
  (Finset.univ.filter (fun b => id b = id a)).min'
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

theorem id_compress {k : ℕ} {B : Type} [DecidableEq B] (id : Fin k → B) (a : Fin k) :
    id (compress id a) = id a := by
  let s := Finset.univ.filter (fun b => id b = id a)
  have ha : s.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem s ha)).2

theorem compress_eq_iff {k : ℕ} {B : Type} [DecidableEq B]
    (id : Fin k → B) (a b : Fin k) : compress id a = compress id b ↔ id a = id b := by
  constructor
  · intro h
    rw [← id_compress id a, ← id_compress id b, h]
  · intro h
    simp only [compress, h]

abbrev FineDraw (k t : ℕ) := Block k t → Equiv.Perm (Fin k)

def finePos {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    (a : Fin k) : Fin k :=
  fine (id a) a

private def lexEmbedding {k m : ℕ} {B : Type} (id : Fin k → B)
    (key : Fin k → Fin m) (perm : B → Equiv.Perm (Fin k))
    (hkey : ∀ a b, key a = key b → id a = id b) : Fin k ↪ (Fin m ×ₗ Fin k) where
  toFun a := toLex (key a, perm (id a) a)
  inj' := by
    intro a b h
    have hpair := toLex.injective h
    have hid := hkey a b (congrArg Prod.fst hpair)
    apply (perm (id b)).injective
    simpa only [hid] using congrArg Prod.snd hpair

/-- Order blocks by their sampled coarse rank and labels within each block by
their sampled fine rank. -/
noncomputable def merged {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    (coarse : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
  rankEmbedding <| lexEmbedding id (fun a => coarse (compress id a)) fine
    (fun a b h => (compress_eq_iff id a b).mp (coarse.injective h))

theorem merged_lt_iff {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    (coarse : Equiv.Perm (Fin k)) (a b : Fin k) :
    merged id fine coarse a < merged id fine coarse b ↔
      coarse (compress id a) < coarse (compress id b) ∨
        (compress id a = compress id b ∧ finePos id fine a < finePos id fine b) := by
  rw [merged, rankEmbedding_lt_iff]
  simp only [lexEmbedding, Function.Embedding.coeFn_mk, Prod.Lex.toLex_lt_toLex,
    Equiv.apply_eq_iff_eq, finePos]

/-- A single permutation representing every sampled within-block order. -/
noncomputable def fineOrder {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t) :
    Equiv.Perm (Fin k) :=
  merged id fine (Equiv.refl _)

theorem fineOrder_lt_iff {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    {a b : Fin k} (h : id a = id b) :
    fineOrder id fine a < fineOrder id fine b ↔ finePos id fine a < finePos id fine b := by
  simpa [fineOrder, (compress_eq_iff _ _ _).mpr h] using
    merged_lt_iff id fine (Equiv.refl _) a b

theorem merged_lt_iff_fineOrder {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    (coarse : Equiv.Perm (Fin k)) (a b : Fin k) :
    merged id fine coarse a < merged id fine coarse b ↔
      coarse (compress id a) < coarse (compress id b) ∨
        (compress id a = compress id b ∧ fineOrder id fine a < fineOrder id fine b) := by
  rw [merged_lt_iff]
  by_cases h : compress id a = compress id b
  · rw [fineOrder_lt_iff id fine ((compress_eq_iff id a b).mp h)]
  · simp [h]

private noncomputable def mergedRaw {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    (coarse : Equiv.Perm (Fin (k + t))) : Equiv.Perm (Fin k) :=
  rankEmbedding <| lexEmbedding id (fun a => coarse (finSumFinEquiv (id a))) fine
    (fun _ _ h => finSumFinEquiv.injective (coarse.injective h))

private theorem mergedRaw_lt_iff {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    (coarse : Equiv.Perm (Fin (k + t))) (a b : Fin k) :
    mergedRaw id fine coarse a < mergedRaw id fine coarse b ↔
      coarse (finSumFinEquiv (id a)) < coarse (finSumFinEquiv (id b)) ∨
        (id a = id b ∧ finePos id fine a < finePos id fine b) := by
  rw [mergedRaw, rankEmbedding_lt_iff]
  simp only [lexEmbedding, Function.Embedding.coeFn_mk, Prod.Lex.toLex_lt_toLex,
    Equiv.apply_eq_iff_eq, finePos]

private theorem flatMean_merged_eq_raw {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    (f : Equiv.Perm (Fin k) → ℝ) :
    flatMean (fun coarse => f (merged id fine coarse)) =
      flatMean (fun coarse => f (mergedRaw id fine coarse)) := by
  classical
  let R := Set.range id
  letI : Fintype R := Fintype.ofFinite R
  let repr : R → Fin k := fun b => Classical.choose b.property
  have hre (b : R) : id (repr b) = b.val := Classical.choose_spec b.property
  let u := (Fintype.equivFin R).symm
  let r (a : Fin k) := u.symm ⟨id a, ⟨a, rfl⟩⟩
  have hr (a : Fin k) : (u (r a)).val = id a := by simp [r]
  let a₁ : R ↪ Fin k := ⟨fun b => compress id (repr b), by
    intro a b hab
    apply Subtype.ext
    simpa only [hre] using (compress_eq_iff id _ _).mp hab⟩
  let a₂ : R ↪ Fin (k + t) := (Function.Embedding.subtype _).trans finSumFinEquiv.toEmbedding
  let e₁ := u.toEmbedding.trans a₁
  let e₂ := u.toEmbedding.trans a₂
  have h₁ (a : Fin k) : e₁ (r a) = compress id a :=
    (compress_eq_iff id _ _).mpr ((hre (u (r a))).trans (hr a))
  have h₂ (a : Fin k) : e₂ (r a) = finSumFinEquiv (id a) :=
    congrArg finSumFinEquiv (hr a)
  have hkey (p : Equiv.Perm (Fin (Fintype.card R))) (a b : Fin k)
      (h : p (r a) = p (r b)) : id a = id b := by
    rw [← hr a, ← hr b, p.injective h]
  let middle (p : Equiv.Perm (Fin (Fintype.card R))) : Equiv.Perm (Fin k) :=
    rankEmbedding (lexEmbedding id (fun a => p (r a)) fine (hkey p))
  have hmiddle (p : Equiv.Perm (Fin (Fintype.card R))) (a b : Fin k) :
      middle p a < middle p b ↔ p (r a) < p (r b) ∨
        (id a = id b ∧ finePos id fine a < finePos id fine b) := by
    simp only [middle, rankEmbedding_lt_iff, lexEmbedding, Function.Embedding.coeFn_mk,
      Prod.Lex.toLex_lt_toLex, finePos]
    exact or_congr Iff.rfl (and_congr ⟨hkey p a b, fun h => by simp [r, h]⟩ Iff.rfl)
  have hl (p : Equiv.Perm (Fin k)) : merged id fine p = middle (restrictOrder e₁ p) := by
    apply perm_ext_of_compare
    intro a b
    rw [merged_lt_iff, hmiddle, restrictOrder_lt_iff, h₁, h₁, compress_eq_iff]
  have hr' (p : Equiv.Perm (Fin (k+t))) : mergedRaw id fine p = middle (restrictOrder e₂ p) := by
    apply perm_ext_of_compare
    intro a b
    rw [mergedRaw_lt_iff, hmiddle, restrictOrder_lt_iff, h₂, h₂]
  simp_rw [hl, hr']
  exact (flatMean_restrictOrder e₁ (f ∘ middle)).trans
    (flatMean_restrictOrder e₂ (f ∘ middle)).symm

private def reindex {I A : Type} (p : Equiv.Perm I) (e : Equiv.Perm A) :
    Equiv.Perm (I → A) where
  toFun f a := e (f (p a))
  invFun f a := e.symm (f (p.symm a))
  left_inv f := by funext a; simp
  right_inv f := by funext a; simp

private def permPrecomp {A : Type} (p : Equiv.Perm A) : Equiv.Perm (Equiv.Perm A) where
  toFun q := p.trans q
  invFun q := p.symm.trans q
  left_inv q := by ext a; simp
  right_inv q := by ext a; simp

private def permPostcomp {A : Type} (p : Equiv.Perm A) : Equiv.Perm (Equiv.Perm A) where
  toFun q := q.trans p
  invFun q := q.trans p.symm
  left_inv q := by ext a; simp
  right_inv q := by ext a; simp

private def blockPerm {k t : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (Block k t) :=
  p.sumCongr (Equiv.refl (Fin t))

private def rawPerm {k t : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + t)) :=
  finSumFinEquiv.symm.trans ((blockPerm (t := t) p).trans finSumFinEquiv)

private theorem blockId_reindex {k t : ℕ} (p : Equiv.Perm (Fin k))
    (tag : Fin k → Bool) (bin : Fin k → Fin t) (a : Fin k) :
    blockPerm p (blockId (reindex p (Equiv.refl _) tag) (reindex p (Equiv.refl _) bin) a) =
      blockId tag bin (p a) := by
  cases h : tag (p a) <;> simp [blockId, blockPerm, reindex, h]

private theorem mergedRaw_reindex {k t : ℕ} (p : Equiv.Perm (Fin k))
    (tag : Fin k → Bool) (bin : Fin k → Fin t) (fine : FineDraw k t)
    (coarse : Equiv.Perm (Fin (k + t))) :
    mergedRaw (blockId (reindex p (Equiv.refl _) tag) (reindex p (Equiv.refl _) bin))
        (reindex (blockPerm p) (permPrecomp p) fine) (permPrecomp (rawPerm p) coarse) =
      p.trans (mergedRaw (blockId tag bin) fine coarse) := by
  let original := blockId tag bin
  let moved := blockId (reindex p (Equiv.refl _) tag) (reindex p (Equiv.refl _) bin)
  have hblock (a : Fin k) : blockPerm p (moved a) = original (p a) :=
    blockId_reindex p tag bin a
  have hcoarse (a : Fin k) :
      permPrecomp (rawPerm p) coarse (finSumFinEquiv (moved a)) =
        coarse (finSumFinEquiv (original (p a))) := by
    simp only [permPrecomp, Equiv.coe_fn_mk, Equiv.trans_apply, rawPerm, Equiv.symm_apply_apply,
      hblock]
  have hfine (a : Fin k) :
      finePos moved (reindex (blockPerm p) (permPrecomp p) fine) a =
        finePos original fine (p a) := by
    simp only [finePos, reindex, Equiv.coe_fn_mk, permPrecomp, Equiv.trans_apply, hblock]
  have heq (a b : Fin k) : moved a = moved b ↔ original (p a) = original (p b) := by
    rw [← hblock, ← hblock, Equiv.apply_eq_iff_eq]
  apply perm_ext_of_compare
  intro a b
  change mergedRaw moved _ _ a < mergedRaw moved _ _ b ↔
    mergedRaw original fine coarse (p a) < mergedRaw original fine coarse (p b)
  simp only [mergedRaw_lt_iff, hcoarse, hfine, heq]

private theorem uniform_mean_reindex {A : Type} [Fintype A] [Nonempty A]
    (e : Equiv.Perm A) (f : A → ℝ) :
    (uniform : FiniteLaw A).mean (fun x => f (e x)) = uniform.mean f := by
  simpa only [uniform_mean, flatMean] using flatMean_equiv e f

private theorem product_uniform_mean_reindex {I A : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] (p : Equiv.Perm I) (e : Equiv.Perm A) (f : (I → A) → ℝ) :
    (product (fun _ : I => (uniform : FiniteLaw A))).mean (fun x => f (reindex p e x)) =
      (product (fun _ : I => (uniform : FiniteLaw A))).mean f := by
  unfold mean
  apply Fintype.sum_equiv (reindex p e)
  intro x
  rfl

/-- The merged order is uniform when tags, bins, fine permutations, and the
coarse permutation are sampled independently and uniformly. -/
theorem mean_merged_uniform {k t : ℕ} (ht : 0 < t) (f : Equiv.Perm (Fin k) → ℝ) :
    letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
    (product (fun _ : Fin k => (uniform : FiniteLaw Bool))).mean
      (fun tag => (product (fun _ : Fin k => (uniform : FiniteLaw (Fin t)))).mean
        (fun bin => (product (fun _ : Block k t => (uniform : FiniteLaw (Equiv.Perm (Fin k))))).mean
          (fun fine => (uniform : FiniteLaw (Equiv.Perm (Fin k))).mean
            (fun coarse => f (merged (blockId tag bin) fine coarse))))) =
      (uniform : FiniteLaw (Equiv.Perm (Fin k))).mean f := by
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let tagLaw := product (fun _ : Fin k => (uniform : FiniteLaw Bool))
  let binLaw := product (fun _ : Fin k => (uniform : FiniteLaw (Fin t)))
  let fineLaw := product (fun _ : Block k t => (uniform : FiniteLaw (Equiv.Perm (Fin k))))
  let coarseLaw : FiniteLaw (Equiv.Perm (Fin (k + t))) := uniform
  let permLaw : FiniteLaw (Equiv.Perm (Fin k)) := uniform
  let avg (g : Equiv.Perm (Fin k) → ℝ) :=
    tagLaw.mean fun tag => binLaw.mean fun bin => fineLaw.mean fun fine =>
      coarseLaw.mean fun coarse => g (mergedRaw (blockId tag bin) fine coarse)
  have hraw :
      tagLaw.mean (fun tag => binLaw.mean (fun bin => fineLaw.mean (fun fine =>
        permLaw.mean (fun coarse => f (merged (blockId tag bin) fine coarse))))) = avg f := by
    apply tagLaw.mean_congr
    intro tag _
    apply binLaw.mean_congr
    intro bin _
    apply fineLaw.mean_congr
    intro fine _
    simpa only [permLaw, coarseLaw, uniform_mean, flatMean] using
      flatMean_merged_eq_raw (blockId tag bin) fine f
  have hInvariant (p : Equiv.Perm (Fin k)) : avg (fun q => f (p.trans q)) = avg f := by
    let stat (tag : Fin k → Bool) (bin : Fin k → Fin t) (fine : FineDraw k t)
        (coarse : Equiv.Perm (Fin (k + t))) := f (mergedRaw (blockId tag bin) fine coarse)
    have hchange :
        avg (fun q => f (p.trans q)) =
          tagLaw.mean (fun tag => binLaw.mean (fun bin => fineLaw.mean (fun fine =>
            coarseLaw.mean (fun coarse =>
              stat (reindex p (Equiv.refl _) tag) (reindex p (Equiv.refl _) bin)
                (reindex (blockPerm p) (permPrecomp p) fine) (permPrecomp (rawPerm p) coarse))))) := by
      simp only [avg, stat, mergedRaw_reindex]
    rw [hchange]
    rw [show tagLaw.mean (fun tag => binLaw.mean (fun bin => fineLaw.mean
        (fun fine => coarseLaw.mean (fun coarse =>
          stat (reindex p (Equiv.refl _) tag) (reindex p (Equiv.refl _) bin)
            (reindex (blockPerm p) (permPrecomp p) fine) (permPrecomp (rawPerm p) coarse))))) =
        tagLaw.mean (fun tag => binLaw.mean (fun bin => fineLaw.mean
        (fun fine => coarseLaw.mean (fun coarse =>
          stat tag (reindex p (Equiv.refl _) bin) (reindex (blockPerm p) (permPrecomp p) fine)
            (permPrecomp (rawPerm p) coarse))))) from
      product_uniform_mean_reindex p (Equiv.refl Bool) (fun tag => binLaw.mean (fun bin =>
        fineLaw.mean (fun fine => coarseLaw.mean (fun coarse =>
          stat tag (reindex p (Equiv.refl _) bin) (reindex (blockPerm p) (permPrecomp p) fine)
            (permPrecomp (rawPerm p) coarse)))))]
    apply tagLaw.mean_congr
    intro tag _
    rw [show binLaw.mean (fun bin => fineLaw.mean (fun fine => coarseLaw.mean
        (fun coarse => stat tag (reindex p (Equiv.refl _) bin)
          (reindex (blockPerm p) (permPrecomp p) fine) (permPrecomp (rawPerm p) coarse)))) =
        binLaw.mean (fun bin => fineLaw.mean (fun fine => coarseLaw.mean
        (fun coarse => stat tag bin
          (reindex (blockPerm p) (permPrecomp p) fine) (permPrecomp (rawPerm p) coarse)))) from
      product_uniform_mean_reindex p (Equiv.refl (Fin t)) (fun bin => fineLaw.mean
        (fun fine => coarseLaw.mean (fun coarse => stat tag bin
          (reindex (blockPerm p) (permPrecomp p) fine) (permPrecomp (rawPerm p) coarse))))]
    apply binLaw.mean_congr
    intro bin _
    rw [show fineLaw.mean (fun fine => coarseLaw.mean
        (fun coarse => stat tag bin (reindex (blockPerm p) (permPrecomp p) fine)
          (permPrecomp (rawPerm p) coarse))) =
        fineLaw.mean (fun fine => coarseLaw.mean
        (fun coarse => stat tag bin fine (permPrecomp (rawPerm p) coarse))) from
      product_uniform_mean_reindex (blockPerm p) (permPrecomp p) (fun fine => coarseLaw.mean
        (fun coarse => stat tag bin fine (permPrecomp (rawPerm p) coarse)))]
    apply fineLaw.mean_congr
    intro fine _
    exact uniform_mean_reindex (permPrecomp (rawPerm p)) (stat tag bin fine)
  change tagLaw.mean (fun tag => binLaw.mean (fun bin => fineLaw.mean (fun fine =>
    permLaw.mean (fun coarse => f (merged (blockId tag bin) fine coarse))))) = permLaw.mean f
  rw [hraw]
  calc
    avg f = permLaw.mean (fun p => avg (fun q => f (p.trans q))) := by
      simp only [hInvariant, mean_const]
    _ = avg (fun q => permLaw.mean (fun p => f (p.trans q))) := by
      simp only [avg]
      rw [mean_comm permLaw tagLaw]
      simp_rw [mean_comm permLaw binLaw, mean_comm permLaw fineLaw, mean_comm permLaw coarseLaw]
    _ = _ := by
      simp only [avg]
      have havg (q : Equiv.Perm (Fin k)) :
          permLaw.mean (fun p => f (p.trans q)) = permLaw.mean f :=
        uniform_mean_reindex (permPostcomp q) f
      simp only [havg, mean_const]

end QuasiKernelBounds.SamplerUniform

/- QuasiKernelBounds.SamplerRaw -/
set_option autoImplicit false

namespace QuasiKernelBounds.SamplerRaw

open BorelGraphMission FiniteLaw
attribute [local instance] Classical.propDecidable

variable {n c k : ℕ} {T eta xi : ℝ}
  (H : HeavyProcess n c k) (P : SamplerParameters T eta xi H.D) (hHEps : H.eps = P.eps)
  (D : Digraph (Fin n)) (hD : IsOriented D)

abbrev RawOutcome (n c k t : ℕ) := (Fin c → Option (Fin k)) × LowProcess.Outcome n c k t

noncomputable def low (τ : ClassLabelTags c k) :
    LowProcess (lowCandidates H P τ hHEps) D P.cap P.lambda :=
  LowProcess.ofBounds (lowCandidates H P τ hHEps) D hD P.cap P.lambda P.lambda_pos.le P.lambda_upper

noncomputable def law (τ : ClassLabelTags c k) : FiniteLaw (RawOutcome n c k P.bins) :=
  (H.law τ).tensor (low H P hHEps D hD τ).law

def blockId (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins) :
    Fin k → SamplerUniform.Block k P.bins :=
  SamplerUniform.blockId τ.2 ω.2.1.1.2

noncomputable def picked (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins) : Finset (Fin n) :=
  Finset.univ.filter (fun x =>
    if H.high x then H.selected τ ω.1 x else LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 x)

theorem mem_picked_high (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins) {x : Fin n}
    (hx : H.high x) : x ∈ picked H P hHEps τ ω ↔ H.selected τ ω.1 x := by
  simp [picked, hx]

theorem mem_picked_low (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins) {x : Fin n}
    (hx : ¬ H.high x) : x ∈ picked H P hHEps τ ω ↔ LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 x := by
  simp [picked, hx]

theorem low_pos {τ : ClassLabelTags c k} {ω : RawOutcome n c k P.bins}
    (hω : 0 < (law H P hHEps D hD τ).mass ω) : 0 < (low H P hHEps D hD τ).law.mass ω.2 :=
  pos_of_mul_pos_right hω ((H.law τ).nonneg _)

theorem support (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins)
    (hω : 0 < (law H P hHEps D hD τ).mass ω) {x : Fin n} (hx : x ∈ picked H P hHEps τ ω) :
    tagMatch H.classOf H.label H.high τ x := by
  by_cases hh : H.high x
  · exact H.selected_tagMatch ((mem_picked_high H P hHEps τ ω hh).1 hx)
  · exact ((low H P hHEps D hD τ).picked_support ω.2 (low_pos H P hHEps D hD hω)
      ((mem_picked_low H P hHEps τ ω hh).1 hx)).2.2

theorem tag_high {τ : ClassLabelTags c k} {x : Fin n}
    (hx : H.high x) (hτ : tagMatch H.classOf H.label H.high τ x) :
    τ.1 (H.classOf x) = true ∧ τ.2 (H.label x) = true := by
  simpa [tagMatch, hx] using hτ

theorem tag_low {τ : ClassLabelTags c k} {x : Fin n}
    (hx : ¬ H.high x) (hτ : tagMatch H.classOf H.label H.high τ x) :
    τ.1 (H.classOf x) = false ∧ τ.2 (H.label x) = false := by
  simpa [tagMatch, hx] using hτ

theorem blockId_high (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins)
    {x : Fin n} (hx : H.high x) (hτ : tagMatch H.classOf H.label H.high τ x) :
    blockId H P τ ω (H.label x) = Sum.inl (H.label x) := by
  simp [blockId, SamplerUniform.blockId, (tag_high H hx hτ).2]

theorem blockId_low (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins)
    {x : Fin n} (hx : ¬ H.high x) (hτ : tagMatch H.classOf H.label H.high τ x)
    (hc : (lowCandidates H P τ hHEps).candidate ω.2.1 x) :
    blockId H P τ ω (H.label x) = Sum.inr (ω.2.1.1.1 (H.classOf x)) := by
  have heq : ω.2.1.1.1 (H.classOf x) = ω.2.1.1.2 (H.label x) := hc.1
  simp [blockId, SamplerUniform.blockId, (tag_low H hx hτ).2, heq]

theorem rawWithin (hproper : ∀ x y, H.classOf x = H.classOf y → D.Arc x y → H.label x ≠ H.label y)
    (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins) (hω : 0 < (law H P hHEps D hD τ).mass ω)
    {x y : Fin n} (hx : x ∈ picked H P hHEps τ ω) (hy : y ∈ picked H P hHEps τ ω)
    (hc : H.classOf x = H.classOf y) (hxy : D.Arc x y) :
    SamplerUniform.compress (blockId H P τ ω) (H.label x) =
        SamplerUniform.compress (blockId H P τ ω) (H.label y) ∧
      SamplerUniform.fineOrder (blockId H P τ ω) ω.2.2.1 (H.label x) <
        SamplerUniform.fineOrder (blockId H P τ ω) ω.2.2.1 (H.label y) := by
  have ht₁ := support H P hHEps D hD τ ω hω hx
  have ht₂ := support H P hHEps D hD τ ω hω hy
  by_cases h₁ : H.high x <;> by_cases h₂ : H.high y
  · exact (hproper x y hc hxy (H.selected_same_label ((mem_picked_high H P hHEps τ ω h₁).1 hx)
      ((mem_picked_high H P hHEps τ ω h₂).1 hy) hc)).elim
  · have hl := (tag_high H h₁ ht₁).1
    rw [hc, (tag_low H h₂ ht₂).1] at hl
    exact Bool.noConfusion hl
  · have hl := (tag_low H h₁ ht₁).1
    rw [hc, (tag_high H h₂ ht₂).1] at hl
    exact Bool.noConfusion hl
  · let L := low H P hHEps D hD τ
    have hL := low_pos H P hHEps D hD hω
    have hpx := (mem_picked_low H P hHEps τ ω h₁).1 hx
    have hpy := (mem_picked_low H P hHEps τ ω h₂).1 hy
    have hb₁ := blockId_low H P hHEps τ ω h₁ ht₁ (L.picked_support ω.2 hL hpx).1
    have hb₂ := blockId_low H P hHEps τ ω h₂ ht₂ (L.picked_support ω.2 hL hpy).1
    have hb : blockId H P τ ω (H.label x) = blockId H P τ ω (H.label y) := by rw [hb₁, hb₂, hc]
    have hl := (L.local_support ω.2.1 ω.2.2.1 ω.2.2.2 (L.law_positive ω.2 hL).2 (H.classOf x)).2
    have hmem₁ : x ∈ ω.2.2.2 (H.classOf x) := hpx
    have hmem₂ : y ∈ ω.2.2.2 (H.classOf x) := by
      rw [hc]
      exact hpy
    refine ⟨(SamplerUniform.compress_eq_iff _ _ _).2 hb, (SamplerUniform.fineOrder_lt_iff _ _ hb).2 ?_⟩
    unfold SamplerUniform.finePos
    rw [hb₁, hb₂, ← hc]
    exact hl hmem₁ hmem₂ hxy

theorem mean_law_order (τ : ClassLabelTags c k)
    (f : (Fin k → Fin P.bins) → LowProcess.FineDraw k P.bins → ℝ) :
    (law H P hHEps D hD τ).mean (fun ω => f ω.2.1.1.2 ω.2.2.1) =
      (classLabelBinLaw c k P.bins P.bins_pos).mean
        (fun bin => (LowProcess.fineLaw k P.bins).mean (fun fine => f bin.2 fine)) := by
  classical
  simp only [law, LowProcess.law, LowProcess.condLaw, mean_tensor,
    mean_join, mean_const, CandidateProcess.law, classLabelBinLaw]

end QuasiKernelBounds.SamplerRaw

/- QuasiKernelBounds.SamplerCalibration -/
set_option autoImplicit false

namespace QuasiKernelBounds

open FiniteLaw

/-- The tagged sample before its vertex marginals are calibrated by thinning. -/
structure TagRawSample {n k c : ℕ} (classOf : Fin n → Fin c) (label : Fin n → Fin k)
    (high : Fin n → Prop) (q eta xi : ℝ) where
  Outcome : Type
  finiteOutcome : Fintype Outcome
  law : ClassLabelTags c k → @FiniteLaw Outcome finiteOutcome
  picked : ClassLabelTags c k → Outcome → Finset (Fin n)
  block : ClassLabelTags c k → Outcome → Fin k → Fin k
  q_nonneg : 0 ≤ q
  support : ∀ τ ω x, 0 < (law τ).mass ω → x ∈ picked τ ω →
    tagMatch classOf label high τ x
  marginal_lower : ∀ τ x, tagMatch classOf label high τ x →
    4 * q ≤ (law τ).prob (fun ω => x ∈ picked τ ω)
  pair_relative : ∀ τ x y, classOf x ≠ classOf y → label x ≠ label y →
    (law τ).prob (fun ω => x ∈ picked τ ω ∧ y ∈ picked τ ω) ≤
      (1 + eta) * (law τ).prob (fun ω => x ∈ picked τ ω) *
        (law τ).prob (fun ω => y ∈ picked τ ω)
  pair_same_relative : ∀ τ x y, classOf x ≠ classOf y → label x ≠ label y →
    (law τ).prob (fun ω => x ∈ picked τ ω ∧ y ∈ picked τ ω ∧ block τ ω (label x) = block τ ω (label y)) ≤
      xi * (law τ).prob (fun ω => x ∈ picked τ ω) *
        (law τ).prob (fun ω => y ∈ picked τ ω)

namespace TagRawSample

variable {n k c : ℕ} {classOf : Fin n → Fin c} {label : Fin n → Fin k}
    {high : Fin n → Prop} {q eta xi : ℝ}
    (P : TagRawSample classOf label high q eta xi)

instance : Fintype P.Outcome := P.finiteOutcome

noncomputable def marginal (τ : ClassLabelTags c k) (x : Fin n) : ℝ :=
  (P.law τ).prob (fun ω => x ∈ P.picked τ ω)

noncomputable def rate (τ : ClassLabelTags c k) (x : Fin n) : ℝ := by
  classical
  exact if tagMatch classOf label high τ x then 4 * q / P.marginal τ x else 0

include P in
private theorem desired_nonneg : 0 ≤ 4 * q := mul_nonneg (by norm_num) P.q_nonneg

private theorem rate_nonneg (τ : ClassLabelTags c k) (x : Fin n) : 0 ≤ P.rate τ x := by
  classical
  by_cases hx : tagMatch classOf label high τ x
  · simpa [rate,hx] using
      (ratio_mul_eq_of_le P.desired_nonneg (P.marginal_lower τ x hx)).1
  · simp [rate,hx]

private theorem rate_le_one (τ : ClassLabelTags c k) (x : Fin n) : P.rate τ x ≤ 1 := by
  classical
  by_cases hx : tagMatch classOf label high τ x
  · simpa [rate,hx] using
      (ratio_mul_eq_of_le P.desired_nonneg (P.marginal_lower τ x hx)).2.1
  · simp [rate,hx]

open scoped Classical in
private theorem rate_mul_marginal (τ : ClassLabelTags c k) (x : Fin n) :
    P.rate τ x * P.marginal τ x = if tagMatch classOf label high τ x then 4*q else 0 := by
  classical
  by_cases hx : tagMatch classOf label high τ x
  · simpa [rate,hx] using
      (ratio_mul_eq_of_le P.desired_nonneg (P.marginal_lower τ x hx)).2.2
  · simp [rate,hx]

abbrev CalibratedOutcome :=
  Σ _ : ClassLabelTags c k, Σ _ : P.Outcome, Fin n → Bool

noncomputable def conditionalLaw (τ : ClassLabelTags c k) :
    FiniteLaw (Σ _ : P.Outcome, Fin n → Bool) :=
  (P.law τ).thinning (P.rate τ) (P.rate_nonneg τ) (P.rate_le_one τ)

noncomputable def calibratedLaw : FiniteLaw P.CalibratedOutcome :=
  (classLabelTagLaw c k).join P.conditionalLaw

def calibratedPick (ω : P.CalibratedOutcome) : Finset (Fin n) :=
  thinned (P.picked ω.1) ω.2

theorem calibratedSubset (ω : P.CalibratedOutcome) :
    P.calibratedPick ω ⊆ P.picked ω.1 ω.2.1 :=
  thinned_subset (P.picked ω.1) ω.2

theorem calibratedRawPos (ω : P.CalibratedOutcome) (hω : 0 < P.calibratedLaw.mass ω) :
    0 < (P.law ω.1).mass ω.2.1 := by
  by_contra! hn
  have hz := le_antisymm hn ((P.law ω.1).nonneg ω.2.1)
  unfold calibratedLaw conditionalLaw thinning join at hω
  simp only [hz,zero_mul,mul_zero,lt_self_iff_false] at hω

theorem calibratedLaw_mean_projection (stat : ClassLabelTags c k → P.Outcome → ℝ) :
    P.calibratedLaw.mean (fun ω => stat ω.1 ω.2.1) =
      (classLabelTagLaw c k).mean (fun τ => (P.law τ).mean (stat τ)) := by
  rw [calibratedLaw, mean_join]
  apply mean_congr
  intro τ _
  exact mean_thinning_fst (P.law τ) (P.rate τ) (P.rate_nonneg τ) (P.rate_le_one τ) (stat τ)

theorem calibratedMarginal (x : Fin n) :
    P.calibratedLaw.prob (fun ω => x ∈ P.calibratedPick ω) = q := by
  classical
  rw [calibratedLaw, prob_join]
  have hc (τ : ClassLabelTags c k) :
      (P.conditionalLaw τ).prob (fun ω => x ∈ thinned (P.picked τ) ω) =
        if tagMatch classOf label high τ x then 4*q else 0 := by
    have h := prob_thinning_one (P.law τ) (P.rate τ) (P.rate_nonneg τ) (P.rate_le_one τ)
      (P.picked τ) x (fun _ => True)
    simp only [true_and] at h
    exact h.trans (P.rate_mul_marginal τ x)
  change (classLabelTagLaw c k).mean (fun τ =>
    (P.conditionalLaw τ).prob (fun ω => x ∈ thinned (P.picked τ) ω)) = q
  simp_rw [hc]
  have h (τ : ClassLabelTags c k) :
      (if tagMatch classOf label high τ x then 4*q else 0) =
        (4*q) * (if tagMatch classOf label high τ x then 1 else 0) := by
    split_ifs <;> simp
  simp_rw [h]
  rw [mean_mul_left, ← prob, prob_tagMatch]
  ring

private theorem calibratedPairBound {x y : Fin n} (hc : classOf x ≠ classOf y)
    (hl : label x ≠ label y) (A : ℝ) (event : ClassLabelTags c k → P.Outcome → Prop)
    (hraw : ∀ τ, (P.law τ).prob (fun ω => event τ ω ∧ x ∈ P.picked τ ω ∧ y ∈ P.picked τ ω) ≤
      A * P.marginal τ x * P.marginal τ y) :
    P.calibratedLaw.prob (fun ω => event ω.1 ω.2.1 ∧ x ∈ P.calibratedPick ω ∧
      y ∈ P.calibratedPick ω) ≤ A * q^2 := by
  classical
  have hxy : x ≠ y := fun h => hc (congrArg classOf h)
  let law := classLabelTagLaw c k
  let both (τ : ClassLabelTags c k) := tagMatch classOf label high τ x ∧ tagMatch classOf label high τ y
  rw [calibratedLaw, prob_join]
  change law.mean (fun τ => (P.conditionalLaw τ).prob (fun ω =>
    event τ ω.1 ∧ x ∈ thinned (P.picked τ) ω ∧ y ∈ thinned (P.picked τ) ω)) ≤ A*q^2
  have hpoint (τ : ClassLabelTags c k) :
      (P.conditionalLaw τ).prob (fun ω =>
        event τ ω.1 ∧ x ∈ thinned (P.picked τ) ω ∧ y ∈ thinned (P.picked τ) ω) ≤
      A*(4*q)^2 * (if both τ then 1 else 0) := by
    calc
      _ = P.rate τ x * P.rate τ y *
          (P.law τ).prob (fun ω => event τ ω ∧ x ∈ P.picked τ ω ∧ y ∈ P.picked τ ω) :=
        prob_thinning_two (P.law τ) (P.rate τ) (P.rate_nonneg τ) (P.rate_le_one τ)
          (P.picked τ) hxy (event τ)
      _ ≤ P.rate τ x * P.rate τ y * (A * P.marginal τ x * P.marginal τ y) :=
        mul_le_mul_of_nonneg_left (hraw τ) (mul_nonneg (P.rate_nonneg τ x) (P.rate_nonneg τ y))
      _ = A * (P.rate τ x * P.marginal τ x) * (P.rate τ y * P.marginal τ y) := by ring
      _ = _ := by
        rw [P.rate_mul_marginal, P.rate_mul_marginal]
        unfold both
        by_cases hx : tagMatch classOf label high τ x <;>
          by_cases hy : tagMatch classOf label high τ y <;> simp [hx,hy] <;> ring
  refine (law.mean_mono hpoint).trans_eq ?_
  rw [mean_mul_left]
  have htags : law.mean (fun τ => if both τ then (1:ℝ) else 0) =
      law.prob (fun τ => tagMatch classOf label high τ x ∧ tagMatch classOf label high τ y) := by
    unfold prob
    apply mean_congr
    intro τ _
    by_cases h : both τ
    · have hh : tagMatch classOf label high τ x ∧ tagMatch classOf label high τ y := h
      rw [if_pos h,if_pos hh]
    · have hh : ¬ (tagMatch classOf label high τ x ∧ tagMatch classOf label high τ y) := h
      rw [if_neg h,if_neg hh]
  rw [htags, show law = classLabelTagLaw c k from rfl,
    prob_tagMatch_pair classOf label high x y hc hl]
  ring

theorem calibratedPair {x y : Fin n} (hc : classOf x ≠ classOf y) (hl : label x ≠ label y) :
    P.calibratedLaw.prob (fun ω => x ∈ P.calibratedPick ω ∧ y ∈ P.calibratedPick ω) ≤
      (1+eta)*q^2 := by
  simpa only [true_and] using P.calibratedPairBound hc hl (1+eta) (fun _ _ => True)
    (fun τ => by simpa only [true_and,marginal] using P.pair_relative τ x y hc hl)

theorem calibratedSamePair {x y : Fin n} (hc : classOf x ≠ classOf y) (hl : label x ≠ label y) :
    P.calibratedLaw.prob (fun ω => x ∈ P.calibratedPick ω ∧ y ∈ P.calibratedPick ω ∧
      P.block ω.1 ω.2.1 (label x) = P.block ω.1 ω.2.1 (label y)) ≤ xi*q^2 := by
  let event (τ : ClassLabelTags c k) (ω : P.Outcome) := P.block τ ω (label x) = P.block τ ω (label y)
  have heq (τ : ClassLabelTags c k) :
      (fun ω => event τ ω ∧ x ∈ P.picked τ ω ∧ y ∈ P.picked τ ω) =
        (fun ω => x ∈ P.picked τ ω ∧ y ∈ P.picked τ ω ∧ event τ ω) := by
    funext ω
    exact propext (by tauto)
  have heq' :
      (fun ω : P.CalibratedOutcome => event ω.1 ω.2.1 ∧ x ∈ P.calibratedPick ω ∧
        y ∈ P.calibratedPick ω) =
        (fun ω => x ∈ P.calibratedPick ω ∧ y ∈ P.calibratedPick ω ∧ event ω.1 ω.2.1) := by
    funext ω
    exact propext (by tauto)
  have hh := P.calibratedPairBound hc hl xi event (fun τ => by
    rw [heq τ]
    exact P.pair_same_relative τ x y hc hl)
  rw [heq'] at hh
  exact hh

end TagRawSample
end QuasiKernelBounds

/- QuasiKernelBounds.SamplerRawBounds -/
set_option autoImplicit false

namespace QuasiKernelBounds.SamplerRaw

open BorelGraphMission FiniteLaw
attribute [local instance] Classical.propDecidable

variable {n c k : ℕ} {T eta xi : ℝ}
  (H : HeavyProcess n c k) (P : SamplerParameters T eta xi H.D) (hHEps : H.eps = P.eps)
  (D : Digraph (Fin n)) (hD : IsOriented D)

private noncomputable def marginal (τ : ClassLabelTags c k) (x : Fin n) : ℝ :=
  (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω)

private theorem prob_heavy_only (τ : ClassLabelTags c k) (E : (Fin c → Option (Fin k)) → Prop) :
    (law H P hHEps D hD τ).prob (fun ω => E ω.1) = (H.law τ).prob E := by
  have heq : (fun ω : RawOutcome n c k P.bins => E ω.1) = (fun ω => E ω.1 ∧ True) :=
    funext fun _ => (and_true _).symm
  rw [heq, law, prob_tensor_and _ _ E (fun _ => True), prob_true, mul_one]

private theorem prob_light_only (τ : ClassLabelTags c k) (E : LowProcess.Outcome n c k P.bins → Prop) :
    (law H P hHEps D hD τ).prob (fun ω => E ω.2) = (low H P hHEps D hD τ).law.prob E := by
  have heq : (fun ω : RawOutcome n c k P.bins => E ω.2) = (fun ω => True ∧ E ω.2) :=
    funext fun _ => (true_and _).symm
  rw [heq, law, prob_tensor_and _ _ (fun _ => True) E, prob_true, one_mul]

private theorem marginal_high (τ : ClassLabelTags c k) {x : Fin n} (hx : H.high x) :
    marginal H P hHEps D hD τ x = (H.law τ).prob (fun ω => H.selected τ ω x) := by
  unfold marginal
  calc
    _ = (law H P hHEps D hD τ).prob (fun ω => H.selected τ ω.1 x) := by
      apply prob_congr
      intro ω _
      exact mem_picked_high H P hHEps τ ω hx
    _ = _ := prob_heavy_only H P hHEps D hD τ (fun ω => H.selected τ ω x)

private theorem marginal_low (τ : ClassLabelTags c k) {x : Fin n} (hx : ¬ H.high x) :
    marginal H P hHEps D hD τ x = (low H P hHEps D hD τ).law.prob
      (fun ω => LowProcess.picked (P := lowCandidates H P τ hHEps) ω x) := by
  unfold marginal
  calc
    _ = (law H P hHEps D hD τ).prob
        (fun ω => LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 x) := by
      apply prob_congr
      intro ω _
      exact mem_picked_low H P hHEps τ ω hx
    _ = _ := prob_light_only H P hHEps D hD τ
      (fun ω => LowProcess.picked (P := lowCandidates H P τ hHEps) ω x)

private theorem marginal_low_ge (τ : ClassLabelTags c k) {x : Fin n} (hx : ¬ H.high x)
    (ht : tagMatch H.classOf H.label H.high τ x) :
    (1 - P.beta) * ((P.K : ℝ) / H.D) * P.lambda ≤ marginal H P hHEps D hD τ x := by
  rw [marginal_low H P hHEps D hD τ hx, LowProcess.prob_picked]
  let C := lowCandidates H P τ hHEps
  have hs := C.prob_survives_ge x (show C.allowed x from ⟨hx,ht⟩)
    (lowCandidate_cap_pos H P) (H.class_bound (H.classOf x))
    (lowCandidate_markov_size H P τ hHEps)
  rw [lowCandidate_rate H P τ hHEps] at hs
  simpa only [mul_comm P.lambda] using mul_le_mul_of_nonneg_left hs P.lambda_pos.le

theorem marginal_lower (τ : ClassLabelTags c k) (x : Fin n)
    (ht : tagMatch H.classOf H.label H.high τ x) :
    4 * (T / H.D) ≤ marginal H P hHEps D hD τ x := by
  by_cases hx : H.high x
  · rw [marginal_high H P hHEps D hD τ hx, H.prob_selected, if_pos ⟨hx, ht⟩, hHEps]
    exact P.heavy_bound
  · exact P.raw_bound.trans (marginal_low_ge H P hHEps D hD τ hx ht)

private theorem high_pair (τ : ClassLabelTags c k) {x y : Fin n}
    (hx : H.high x) (hy : H.high y) (hc : H.classOf x ≠ H.classOf y) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧ y ∈ picked H P hHEps τ ω) =
      marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y := by
  rw [marginal_high H P hHEps D hD τ hx, marginal_high H P hHEps D hD τ hy,
    ← H.prob_selected_pair τ hc, ← prob_heavy_only H P hHEps D hD τ]
  apply prob_congr
  intro ω _
  exact and_congr (mem_picked_high H P hHEps τ ω hx) (mem_picked_high H P hHEps τ ω hy)

private theorem mixed_pair (τ : ClassLabelTags c k) {x y : Fin n} (hx : H.high x) (hy : ¬ H.high y) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧ y ∈ picked H P hHEps τ ω) =
      marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y := by
  rw [marginal_high H P hHEps D hD τ hx, marginal_low H P hHEps D hD τ hy]
  calc
    _ = (law H P hHEps D hD τ).prob (fun ω => H.selected τ ω.1 x ∧
        LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 y) := by
      apply prob_congr
      intro ω _
      exact and_congr (mem_picked_high H P hHEps τ ω hx) (mem_picked_low H P hHEps τ ω hy)
    _ = _ := prob_tensor_and (H.law τ) (low H P hHEps D hD τ).law
      (fun ω => H.selected τ ω x) (fun ω => LowProcess.picked (P := lowCandidates H P τ hHEps) ω y)

private theorem low_pair (τ : ClassLabelTags c k) {x y : Fin n}
    (hx : ¬ H.high x) (hy : ¬ H.high y) (hc : H.classOf x ≠ H.classOf y)
    (hl : H.label x ≠ H.label y) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧ y ∈ picked H P hHEps τ ω) ≤
      ((P.K : ℝ) / H.D)^2 * P.lambda^2 + ((P.K : ℝ) / H.D)^2 / (P.bins : ℝ) := by
  calc
    _ = (law H P hHEps D hD τ).prob (fun ω =>
        LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 x ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 y) := by
      apply prob_congr
      intro ω _
      exact and_congr (mem_picked_low H P hHEps τ ω hx) (mem_picked_low H P hHEps τ ω hy)
    _ = (low H P hHEps D hD τ).law.prob (fun ω =>
        LowProcess.picked (P := lowCandidates H P τ hHEps) ω x ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω y) :=
      prob_light_only H P hHEps D hD τ (fun ω =>
        LowProcess.picked (P := lowCandidates H P τ hHEps) ω x ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω y)
    _ ≤ _ := by
      simpa only [lowCandidate_rate H P τ hHEps] using
        (low H P hHEps D hD τ).prob_picked_pair x y hc hl

private theorem factor_low_pair (r lambda beta b : ℝ) (hb : b ≠ 0) (hl : lambda ≠ 0)
    (hβ : 1 - beta ≠ 0) :
    r^2 * lambda^2 + r^2 / b =
      ((1 + 1 / (b * lambda^2)) / (1 - beta)^2) * (((1 - beta) * r * lambda)^2) := by
  field_simp [hb,hl,hβ]

private theorem factor_low_same_pair (r lambda beta b : ℝ) (hb : b ≠ 0) (hl : lambda ≠ 0)
    (hβ : 1 - beta ≠ 0) :
    r^2 / b = (1 / (b * lambda^2 * (1 - beta)^2)) * (((1 - beta) * r * lambda)^2) := by
  field_simp [hb,hl,hβ]

private theorem raw_floor_square_le (τ : ClassLabelTags c k) {x y : Fin n}
    (hx : ¬ H.high x) (hy : ¬ H.high y)
    (htx : tagMatch H.classOf H.label H.high τ x)
    (hty : tagMatch H.classOf H.label H.high τ y) :
    ((1 - P.beta) * ((P.K : ℝ) / H.D) * P.lambda)^2 ≤
      marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y := by
  have hβ : 0 ≤ 1 - P.beta := by linarith [P.beta_le]
  have hq : 0 ≤ (1 - P.beta) * ((P.K : ℝ) / H.D) * P.lambda :=
    mul_nonneg (mul_nonneg hβ (by positivity)) P.lambda_pos.le
  rw [pow_two]
  exact mul_le_mul (marginal_low_ge H P hHEps D hD τ hx htx)
    (marginal_low_ge H P hHEps D hD τ hy hty) hq (prob_nonneg _ _)

private theorem prob_of_bad_tag_left (τ : ClassLabelTags c k) {x : Fin n}
    (hx : ¬ tagMatch H.classOf H.label H.high τ x) (event : RawOutcome n c k P.bins → Prop) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧ event ω) = 0 := by
  rw [← prob_false (law H P hHEps D hD τ)]
  apply prob_congr
  intro ω hw
  exact ⟨fun h => hx (support H P hHEps D hD τ ω hw h.1), False.elim⟩

theorem pair_relative (heta : 0 ≤ eta) (τ : ClassLabelTags c k) {x y : Fin n}
    (hc : H.classOf x ≠ H.classOf y) (hl : H.label x ≠ H.label y) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧ y ∈ picked H P hHEps τ ω) ≤
      (1 + eta) * marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y := by
  have hη : 0 ≤ 1 + eta := by positivity
  have hp₁ : 0 ≤ marginal H P hHEps D hD τ x := prob_nonneg _ _
  have hp₂ : 0 ≤ marginal H P hHEps D hD τ y := prob_nonneg _ _
  have hr : marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y ≤
      (1 + eta) * marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hp₁ hp₂) (by linarith)
  by_cases h₁ : H.high x <;> by_cases h₂ : H.high y
  · exact (high_pair H P hHEps D hD τ h₁ h₂ hc).le.trans hr
  · exact (mixed_pair H P hHEps D hD τ h₁ h₂).le.trans hr
  · rw [show (fun ω : RawOutcome n c k P.bins =>
        x ∈ picked H P hHEps τ ω ∧ y ∈ picked H P hHEps τ ω) =
      (fun ω => y ∈ picked H P hHEps τ ω ∧ x ∈ picked H P hHEps τ ω)
      from funext fun _ => propext and_comm, mixed_pair H P hHEps D hD τ h₂ h₁, mul_comm]
    exact hr
  · by_cases htx : tagMatch H.classOf H.label H.high τ x
    · by_cases hty : tagMatch H.classOf H.label H.high τ y
      · refine (low_pair H P hHEps D hD τ h₁ h₂ hc hl).trans ?_
        have hb : (P.bins : ℝ) ≠ 0 := by exact_mod_cast P.bins_pos.ne'
        have hβ : 1 - P.beta ≠ 0 := by linarith [P.beta_le]
        rw [factor_low_pair _ _ _ _ hb P.lambda_pos.ne' hβ]
        simpa only [← mul_assoc] using
          mul_le_mul P.pair_bound (raw_floor_square_le H P hHEps D hD τ h₁ h₂ htx hty)
          (sq_nonneg _) hη
      · rw [show (fun ω : RawOutcome n c k P.bins =>
          x ∈ picked H P hHEps τ ω ∧ y ∈ picked H P hHEps τ ω) =
          (fun ω => y ∈ picked H P hHEps τ ω ∧ x ∈ picked H P hHEps τ ω)
          from funext fun _ => propext and_comm, prob_of_bad_tag_left H P hHEps D hD τ hty]
        positivity
    · rw [prob_of_bad_tag_left H P hHEps D hD τ htx]
      positivity

private def sameBlock {n c k : ℕ} {T eta xi : ℝ} (H : HeavyProcess n c k)
    (P : SamplerParameters T eta xi H.D) (τ : ClassLabelTags c k)
    (ω : RawOutcome n c k P.bins) (x y : Fin n) : Prop :=
  SamplerUniform.compress (blockId H P τ ω) (H.label x) =
    SamplerUniform.compress (blockId H P τ ω) (H.label y)

private theorem raw_block_id (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins)
    (hω : 0 < (law H P hHEps D hD τ).mass ω) {x : Fin n} (hx : x ∈ picked H P hHEps τ ω) :
    blockId H P τ ω (H.label x) =
      if H.high x then Sum.inl (H.label x) else Sum.inr (ω.2.1.1.1 (H.classOf x)) := by
  have ht := support H P hHEps D hD τ ω hω hx
  by_cases hh : H.high x
  · simpa only [hh, if_true] using blockId_high H P τ ω hh ht
  · have hcan := ((low H P hHEps D hD τ).picked_support ω.2
      (low_pos H P hHEps D hD hω) ((mem_picked_low H P hHEps τ ω hh).1 hx)).1
    simpa only [hh, if_false] using blockId_low H P hHEps τ ω hh ht hcan

private theorem low_same_pair (τ : ClassLabelTags c k) {x y : Fin n}
    (hx : ¬ H.high x) (hy : ¬ H.high y) (hc : H.classOf x ≠ H.classOf y)
    (hl : H.label x ≠ H.label y) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧
      y ∈ picked H P hHEps τ ω ∧ sameBlock H P τ ω x y) ≤
        ((P.K : ℝ) / H.D)^2 / (P.bins : ℝ) := by
  calc
    _ = (law H P hHEps D hD τ).prob (fun ω =>
        ω.2.1.1.1 (H.classOf x) = ω.2.1.1.1 (H.classOf y) ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 x ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 y) := by
      apply prob_congr
      intro ω hω
      constructor
      · rintro ⟨h₁,h₂,hb⟩
        refine ⟨?_, (mem_picked_low H P hHEps τ ω hx).1 h₁,
          (mem_picked_low H P hHEps τ ω hy).1 h₂⟩
        have hid := (SamplerUniform.compress_eq_iff (blockId H P τ ω) _ _).1 hb
        rw [raw_block_id H P hHEps D hD τ ω hω h₁, raw_block_id H P hHEps D hD τ ω hω h₂,
          if_neg hx, if_neg hy] at hid
        exact Sum.inr.inj hid
      · rintro ⟨hb,h₁,h₂⟩
        have hx₀ := (mem_picked_low H P hHEps τ ω hx).2 h₁
        have hy₀ := (mem_picked_low H P hHEps τ ω hy).2 h₂
        refine ⟨hx₀, hy₀, (SamplerUniform.compress_eq_iff (blockId H P τ ω) _ _).2 ?_⟩
        rw [raw_block_id H P hHEps D hD τ ω hω hx₀, raw_block_id H P hHEps D hD τ ω hω hy₀,
          if_neg hx, if_neg hy, hb]
    _ = (low H P hHEps D hD τ).law.prob (fun ω =>
        ω.1.1.1 (H.classOf x) = ω.1.1.1 (H.classOf y) ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω x ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω y) :=
      prob_light_only H P hHEps D hD τ (fun ω =>
        ω.1.1.1 (H.classOf x) = ω.1.1.1 (H.classOf y) ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω x ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω y)
    _ ≤ _ := by
      simpa only [lowCandidate_rate H P τ hHEps] using
        (low H P hHEps D hD τ).prob_picked_pair_same_bin x y hc hl

private theorem same_prob_zero (τ : ClassLabelTags c k) {x y : Fin n}
    (h : ∀ ω, 0 < (law H P hHEps D hD τ).mass ω → x ∈ picked H P hHEps τ ω →
      y ∈ picked H P hHEps τ ω → ¬ sameBlock H P τ ω x y) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧
      y ∈ picked H P hHEps τ ω ∧ sameBlock H P τ ω x y) = 0 := by
  rw [← prob_false (law H P hHEps D hD τ)]
  apply prob_congr
  intro ω hω
  exact ⟨fun hx => h ω hω hx.1 hx.2.1 hx.2.2, False.elim⟩

theorem pair_same_relative (hxi : 0 ≤ xi) (τ : ClassLabelTags c k) {x y : Fin n}
    (hc : H.classOf x ≠ H.classOf y) (hl : H.label x ≠ H.label y) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧
      y ∈ picked H P hHEps τ ω ∧ sameBlock H P τ ω x y) ≤
        xi * marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y := by
  have hp₁ : 0 ≤ marginal H P hHEps D hD τ x := prob_nonneg _ _
  have hp₂ : 0 ≤ marginal H P hHEps D hD τ y := prob_nonneg _ _
  have hz (h : ∀ ω, 0 < (law H P hHEps D hD τ).mass ω → x ∈ picked H P hHEps τ ω →
      y ∈ picked H P hHEps τ ω → ¬ sameBlock H P τ ω x y) :
      (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧
        y ∈ picked H P hHEps τ ω ∧ sameBlock H P τ ω x y) ≤
          xi * marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y :=
    (same_prob_zero H P hHEps D hD τ h).le.trans (by positivity)
  by_cases hh : H.high x ∨ H.high y
  · apply hz
    intro ω hω hx hy hb
    have hid := (SamplerUniform.compress_eq_iff (blockId H P τ ω) _ _).1 hb
    rw [raw_block_id H P hHEps D hD τ ω hω hx, raw_block_id H P hHEps D hD τ ω hω hy] at hid
    by_cases hx₁ : H.high x <;> by_cases hy₁ : H.high y <;>
      simp [hx₁, hy₁, hl] at hid hh
  · push Not at hh
    by_cases htx : tagMatch H.classOf H.label H.high τ x
    · by_cases hty : tagMatch H.classOf H.label H.high τ y
      · refine (low_same_pair H P hHEps D hD τ hh.1 hh.2 hc hl).trans ?_
        have hb : (P.bins : ℝ) ≠ 0 := by exact_mod_cast P.bins_pos.ne'
        have hβ : 1 - P.beta ≠ 0 := by linarith [P.beta_le]
        rw [factor_low_same_pair _ _ _ _ hb P.lambda_pos.ne' hβ]
        simpa only [← mul_assoc] using
          mul_le_mul P.same_bound (raw_floor_square_le H P hHEps D hD τ hh.1 hh.2 htx hty)
          (sq_nonneg _) hxi
      · exact hz (fun ω hω _ hy _ => hty (support H P hHEps D hD τ ω hω hy))
    · exact hz (fun ω hω hx _ _ => htx (support H P hHEps D hD τ ω hω hx))

/-- The tagged heavy and light samplers with all the raw moment bounds used
by the independent marginal calibration. -/
noncomputable def rawSample (hT : 0 ≤ T) (heta : 0 ≤ eta) (hxi : 0 ≤ xi) :
    TagRawSample H.classOf H.label H.high (T / H.D) eta xi where
  Outcome := RawOutcome n c k P.bins
  finiteOutcome := inferInstance
  law := law H P hHEps D hD
  picked := picked H P hHEps
  block τ ω := SamplerUniform.compress (blockId H P τ ω)
  q_nonneg := div_nonneg hT (by positivity)
  support τ ω _ hω h := support H P hHEps D hD τ ω hω h
  marginal_lower τ x h := marginal_lower H P hHEps D hD τ x h
  pair_relative τ _ _ hc hl := pair_relative H P hHEps D hD heta τ hc hl
  pair_same_relative τ _ _ hc hl := pair_same_relative H P hHEps D hD hxi τ hc hl

end QuasiKernelBounds.SamplerRaw

/- QuasiKernelBounds.Sampler -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission FiniteLaw SamplerUniform

/-- Assemble the calibrated vertex sample with the uniform merged label order. -/
private noncomputable def samplerOfParameters {n k c Dmax : ℕ} {T eta xi : ℝ}
    (D : Digraph (Fin n)) (classOf : Fin n → Fin c) (label : Fin n → Fin k)
    (hD : IsOriented D) (hclass : ∀ i, Fintype.card {v // classOf v = i} ≤ Dmax)
    (hproper : ∀ x y, classOf x = classOf y → D.Arc x y → label x ≠ label y)
    (hT : 1 ≤ T) (heta : 0 < eta) (hxi : 0 < xi) (P : SamplerParameters T eta xi Dmax) :
    SamplerData D classOf label (T / Dmax) eta xi := by
  classical
  let H := mkHeavyProcess classOf label hclass P
  have heps : H.eps = P.eps := rfl
  let R := SamplerRaw.rawSample H P heps D hD (zero_le_one.trans hT) heta.le hxi.le
  let rawBlock (τ : ClassLabelTags c k) (u : R.Outcome) := SamplerRaw.blockId H P τ u
  let rawFine (u : R.Outcome) : FineDraw k P.bins := u.2.2.1
  refine
    { Outcome := R.CalibratedOutcome
      finiteOutcome := inferInstance
      law := R.calibratedLaw
      block := fun ω => compress (rawBlock ω.1 ω.2.1)
      fine := fun ω => fineOrder (rawBlock ω.1 ω.2.1) (rawFine ω.2.1)
      selected := R.calibratedPick
      merged := fun ω => merged (rawBlock ω.1 ω.2.1) (rawFine ω.2.1)
      merged_lt_iff := fun ω => merged_lt_iff_fineOrder (rawBlock ω.1 ω.2.1) (rawFine ω.2.1)
      within := ?_
      marginal := R.calibratedMarginal
      pair := fun _ _ => R.calibratedPair
      pair_same_block := ?_
      uniform_merged := ?_ }
  · intro ω hω x hx y hy hc harc
    exact SamplerRaw.rawWithin H P heps D hD hproper ω.1 ω.2.1 (R.calibratedRawPos ω hω)
      (R.calibratedSubset ω hx) (R.calibratedSubset ω hy) hc harc
  · intro x y hc hl
    exact R.calibratedSamePair hc hl
  · intro f
    let stat (τ : ClassLabelTags c k) (u : R.Outcome) :=
      (uniform : FiniteLaw (Equiv.Perm (Fin k))).mean
        (fun coarse => f (merged (rawBlock τ u) (rawFine u) coarse))
    change R.calibratedLaw.mean (fun ω => stat ω.1 ω.2.1) = _
    rw [R.calibratedLaw_mean_projection stat]
    have hOrder (τ : ClassLabelTags c k) :
        (R.law τ).mean (stat τ) =
          (classLabelBinLaw c k P.bins P.bins_pos).mean
            (fun bin => (LowProcess.fineLaw k P.bins).mean (fun fine =>
              (uniform : FiniteLaw (Equiv.Perm (Fin k))).mean (fun coarse =>
                f (merged (blockId τ.2 bin.2) fine coarse)))) :=
      SamplerRaw.mean_law_order H P heps D hD τ (fun bin fine =>
        (uniform : FiniteLaw (Equiv.Perm (Fin k))).mean (fun coarse =>
          f (merged (blockId τ.2 bin) fine coarse)))
    simp only [hOrder, classLabelTagLaw, classLabelBinLaw, mean_tensor, mean_const]
    exact mean_merged_uniform P.bins_pos f

/-- The disjoint-class sampler exists at the required exponential scale. -/
theorem hasDisjointClassSampler : HasDisjointClassSampler := by
  refine ⟨samplerExponent, by norm_num [samplerExponent], ?_⟩
  intro n k c Dmax D classOf label T eta xi hD hclass hproper hT heta heta₁ hxi hxi₁ hlarge
  obtain ⟨P⟩ := sampler_parameters hT heta heta₁ hxi hxi₁ hlarge
  exact ⟨samplerOfParameters D classOf label hD hclass hproper hT heta hxi P⟩

end QuasiKernelBounds

/- QuasiKernelBounds.ForwardResult -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

/-- The mean size of a largest forward set, and the resulting acyclic-set bound. -/
theorem forwardSetMean :
    ∃ c d₀ : ℝ, 0 < c ∧ 0 < d₀ ∧
      ∀ (n k : ℕ) (D : Digraph (Fin n)) (label : Fin n → Fin k),
        0 < n → IsOriented D → ProperLabeling D label → Function.Surjective label →
        ∀ b : ℝ, d₀ ≤ b → meanUnderlyingDegree D ≤ b →
          c * (n : ℝ) * (iterLogFactor b : ℝ) / b ≤ meanForwardSet D label ∧
            ∃ S : Finset (Fin n), InducedAcyclic D S ∧
              c * (n : ℝ) * (iterLogFactor b : ℝ) / b ≤ (S.card : ℝ) :=
  forwardSetMean_of_sampler hasDisjointClassSampler

end QuasiKernelBounds

open QuasiKernelBounds BorelGraphMission

theorem solution :
    ∃ c d₀ : ℝ, 0 < c ∧ 0 < d₀ ∧
      ∀ (n k : ℕ) (D : Digraph (Fin n)) (label : Fin n → Fin k),
        0 < n → IsOriented D → ProperLabeling D label → Function.Surjective label →
        ∀ b : ℝ, d₀ ≤ b → meanUnderlyingDegree D ≤ b →
          c * (n : ℝ) * (iterLogFactor b : ℝ) / b ≤ meanForwardSet D label ∧
            ∃ S : Finset (Fin n), InducedAcyclic D S ∧
              c * (n : ℝ) * (iterLogFactor b : ℝ) / b ≤ (S.card : ℝ) := by
  exact QuasiKernelBounds.forwardSetMean

#print axioms solution
