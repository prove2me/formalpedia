-- Prove2me | Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
-- name    : RectangleTilingsTwoSidedCohortComb
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:26:36.712067+00:00
-- url     : https://prove2.me/theorems/b3e214d1-1311-5149-8dff-744612855a9f
-- title:
--   RectangleTilingsTwoSidedCohortComb

import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires

/-! Actual cohort combs whose private risers can approach either side of the common deck and spine. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings

/-- Unlike a one-sided comb, the two shelves only have to avoid the
literal terminal labels. They can sit between wall-attached mouths. -/
structure TwoSidedCohortComb (n : ℕ) where
  label : Fin (n + 1) → ℤ
  height : Fin (n + 1) → ℤ
  lane : Fin (n + 1) → ℤ
  level : ℤ
  spineY : ℤ
  labels_ordered : StrictMono label
  off_level : ∀ j, height j ≠ level
  off_spine : ∀ j, lane j ≠ spineY

namespace TwoSidedCohortComb

open PrivateCohortComb

variable {n : ℕ} (W : TwoSidedCohortComb n)

def roomSite : Room n → Site 3
  | .inl j => wireSite (W.label j) (W.lane j) (W.height j)
  | .inr (.inl j) => wireSite (W.label j) (W.lane j) W.level
  | .inr (.inr j) => wireSite (W.label j) W.spineY W.level

def linkLow : Link n → Room n
  | .inl j => if W.height j < W.level then terminal j else elbow j
  | .inr (.inl j) => if W.lane j < W.spineY then elbow j else spine j
  | .inr (.inr j) => spine j.castSucc

def linkHigh : Link n → Room n
  | .inl j => if W.height j < W.level then elbow j else terminal j
  | .inr (.inl j) => if W.lane j < W.spineY then spine j else elbow j
  | .inr (.inr j) => spine j.succ

def linkSupport (e : Link n) (u : Site 3) : Prop :=
  GridLinkSupport (W.roomSite (W.linkLow e)) (W.roomSite (W.linkHigh e)) (linkAxis e) u

theorem terminalSupport_iff (j : Fin (n + 1)) (u : Site 3) :
    W.linkSupport (.inl j) u ↔ u 0 = W.label j ∧ u 1 = W.lane j ∧
      min (W.height j) W.level ≤ u 2 ∧ u 2 < max (W.height j) W.level := by
  by_cases h : W.height j < W.level
  · simp [linkSupport, GridLinkSupport, linkLow, linkHigh, linkAxis, roomSite, wireSite, terminal, elbow,
      h, min_eq_left h.le, max_eq_right h.le, Fin.forall_fin_succ]
    tauto
  · have hh := le_of_not_gt h
    simp [linkSupport, GridLinkSupport, linkLow, linkHigh, linkAxis, roomSite, wireSite, terminal, elbow,
      h, min_eq_right hh, max_eq_left hh, Fin.forall_fin_succ]
    tauto

theorem elbowSupport_iff (j : Fin (n + 1)) (u : Site 3) :
    W.linkSupport (.inr (.inl j)) u ↔ u 0 = W.label j ∧
      min (W.lane j) W.spineY ≤ u 1 ∧ u 1 < max (W.lane j) W.spineY ∧ u 2 = W.level := by
  by_cases h : W.lane j < W.spineY
  · simp [linkSupport, GridLinkSupport, linkLow, linkHigh, linkAxis, roomSite, wireSite, elbow, spine,
      h, min_eq_left h.le, max_eq_right h.le, Fin.forall_fin_succ]
    tauto
  · have hh := le_of_not_gt h
    simp [linkSupport, GridLinkSupport, linkLow, linkHigh, linkAxis, roomSite, wireSite, elbow, spine,
      h, min_eq_right hh, max_eq_left hh, Fin.forall_fin_succ]
    tauto

theorem spineSupport_iff (j : Fin n) (u : Site 3) :
    W.linkSupport (.inr (.inr j)) u ↔
      W.label j.castSucc ≤ u 0 ∧ u 0 < W.label j.succ ∧ u 1 = W.spineY ∧ u 2 = W.level := by
  simp [linkSupport, GridLinkSupport, linkLow, linkHigh, linkAxis, spine, roomSite, wireSite, Fin.forall_fin_succ]

private theorem roomSite_injective : Function.Injective W.roomSite := by
  intro a b h
  have h0 := congrFun h (0 : Fin 3)
  have h1 := congrFun h (1 : Fin 3)
  have h2 := congrFun h (2 : Fin 3)
  rcases a with j | j | j <;> rcases b with k | k | k <;>
    simp only [roomSite, wireSite_x, wireSite_y, wireSite_z] at h0 h1 h2
  · exact congrArg Sum.inl (W.labels_ordered.injective h0)
  · exact (W.off_level j h2).elim
  · exact (W.off_spine j h1).elim
  · exact (W.off_level k h2.symm).elim
  · exact congrArg elbow (W.labels_ordered.injective h0)
  · exact (W.off_spine j h1).elim
  · exact (W.off_spine k h1.symm).elim
  · exact (W.off_spine k h1.symm).elim
  · exact congrArg spine (W.labels_ordered.injective h0)

private theorem ordered (e : Link n) :
    W.roomSite (W.linkLow e) (linkAxis e) < W.roomSite (W.linkHigh e) (linkAxis e) := by
  rcases e with j | j | j
  · have hn := W.off_level j
    by_cases h : W.height j < W.level
    · simp [linkLow, linkHigh, linkAxis, terminal, elbow, roomSite, h]
    · have hRev : W.level < W.height j := by omega
      simpa [linkLow, linkHigh, linkAxis, terminal, elbow, roomSite, h] using hRev
  · have hn := W.off_spine j
    by_cases h : W.lane j < W.spineY
    · simp [linkLow, linkHigh, linkAxis, elbow, spine, roomSite, h]
    · have hRev : W.spineY < W.lane j := by omega
      simpa [linkLow, linkHigh, linkAxis, elbow, spine, roomSite, h] using hRev
  · exact W.labels_ordered (show j.castSucc < j.succ by
      change j.val < j.val + 1
      omega)

private theorem aligned (e : Link n) (i : Fin 3) (hi : i ≠ linkAxis e) :
    W.roomSite (W.linkLow e) i = W.roomSite (W.linkHigh e) i := by
  rcases e with j | j | j
  · by_cases h : W.height j < W.level <;> fin_cases i <;>
      first | exact (hi rfl).elim | simp [linkLow, linkHigh, terminal, elbow, roomSite, wireSite, h]
  · by_cases h : W.lane j < W.spineY <;> fin_cases i <;>
      first | exact (hi rfl).elim | simp [linkLow, linkHigh, elbow, spine, roomSite, wireSite, h]
  · fin_cases i <;> simp_all [linkLow, linkHigh, linkAxis, spine, roomSite, wireSite]

private theorem index_eq_of_spine_bounds (j : Fin n) (k : Fin (n + 1))
    (hlo : W.label j.castSucc ≤ W.label k) (hhi : W.label k < W.label j.succ) :
    k = j.castSucc := by
  have h₁ := W.labels_ordered.le_iff_le.mp hlo
  have h₂ := W.labels_ordered.lt_iff_lt.mp hhi
  change j.val ≤ k.val at h₁
  change k.val < j.val + 1 at h₂
  apply Fin.ext
  change k.val = j.val
  omega

private theorem room_on_link (e : Link n) (v : Room n) (h : W.linkSupport e (W.roomSite v)) :
    v = W.linkLow e := by
  rcases e with j | j | j
  · rw [W.terminalSupport_iff] at h
    rcases v with k | k | k <;> simp only [roomSite, wireSite_x, wireSite_y, wireSite_z] at h
    · have hIndex : k = j := W.labels_ordered.injective h.1
      subst k
      have hp : W.height j < W.level := by omega
      simp [linkLow, hp, terminal]
    · have hIndex : k = j := W.labels_ordered.injective h.1
      subst k
      have hp : ¬ W.height j < W.level := by omega
      simp [linkLow, hp, elbow]
    · exact (W.off_spine j h.2.1.symm).elim
  · rw [W.elbowSupport_iff] at h
    rcases v with k | k | k <;> simp only [roomSite, wireSite_x, wireSite_y, wireSite_z] at h
    · exact (W.off_level k h.2.2.2).elim
    · have hIndex : k = j := W.labels_ordered.injective h.1
      subst k
      have hp : W.lane j < W.spineY := by omega
      simp [linkLow, hp, elbow]
    · have hIndex : k = j := W.labels_ordered.injective h.1
      subst k
      have hp : ¬ W.lane j < W.spineY := by omega
      simp [linkLow, hp, spine]
  · rw [W.spineSupport_iff] at h
    rcases v with k | k | k <;> simp only [roomSite, wireSite_x, wireSite_y, wireSite_z] at h
    · exact (W.off_spine k h.2.2.1).elim
    · exact (W.off_spine k h.2.2.1).elim
    · exact congrArg spine (W.index_eq_of_spine_bounds j k h.1 h.2.1)

private theorem spineSupports_unique {j k : Fin n} {u : Site 3}
    (hj : W.linkSupport (.inr (.inr j)) u) (hk : W.linkSupport (.inr (.inr k)) u) : j = k := by
  rw [W.spineSupport_iff] at hj hk
  by_contra hne
  have hsep : ∀ a b : Fin n, a < b → W.label a.succ ≤ W.label b.castSucc := by
    intro a b hab
    apply W.labels_ordered.monotone
    change a.val + 1 ≤ b.val
    exact hab
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge ((hsep j k h).trans hk.1)) hj.2.1
  · exact (not_lt_of_ge ((hsep k j h).trans hj.1)) hk.2.1

private theorem site_eq_of_coords {u v : Site 3}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

private theorem meeting_room {e f : Link n} (hne : e ≠ f) {u : Site 3}
    (he : W.linkSupport e u) (hf : W.linkSupport f u) :
    ∃ v : Room n, u = W.roomSite v ∧ linkAxis e ≠ linkAxis f := by
  rcases e with j | j | j <;> rcases f with k | k | k
  · rw [W.terminalSupport_iff] at he hf
    exact (hne (congrArg Sum.inl (W.labels_ordered.injective (he.1.symm.trans hf.1)))).elim
  · rw [W.terminalSupport_iff] at he
    rw [W.elbowSupport_iff] at hf
    obtain rfl := W.labels_ordered.injective (he.1.symm.trans hf.1)
    exact ⟨elbow j, site_eq_of_coords he.1 he.2.1 hf.2.2.2, show (2 : Fin 3) ≠ 1 from by decide⟩
  · rw [W.terminalSupport_iff] at he
    rw [W.spineSupport_iff] at hf
    exact (W.off_spine j (he.2.1.symm.trans hf.2.2.1)).elim
  · rw [W.elbowSupport_iff] at he
    rw [W.terminalSupport_iff] at hf
    obtain rfl := W.labels_ordered.injective (he.1.symm.trans hf.1)
    exact ⟨elbow j, site_eq_of_coords he.1 hf.2.1 he.2.2.2, show (1 : Fin 3) ≠ 2 from by decide⟩
  · rw [W.elbowSupport_iff] at he hf
    obtain rfl := W.labels_ordered.injective (he.1.symm.trans hf.1)
    exact (hne rfl).elim
  · rw [W.elbowSupport_iff] at he
    rw [W.spineSupport_iff] at hf
    exact ⟨spine j, site_eq_of_coords he.1 hf.2.2.1 hf.2.2.2, show (1 : Fin 3) ≠ 0 from by decide⟩
  · rw [W.spineSupport_iff] at he
    rw [W.terminalSupport_iff] at hf
    exact (W.off_spine k (hf.2.1.symm.trans he.2.2.1)).elim
  · rw [W.spineSupport_iff] at he
    rw [W.elbowSupport_iff] at hf
    exact ⟨spine k, site_eq_of_coords hf.1 he.2.2.1 he.2.2.2, show (0 : Fin 3) ≠ 1 from by decide⟩
  · obtain rfl := W.spineSupports_unique he hf
    exact (hne rfl).elim

def skeleton : RectilinearNetworkSkeleton (Room n) (Link n) where
  site := W.roomSite
  axis := linkAxis
  left := W.linkLow
  right := W.linkHigh
  site_injective := W.roomSite_injective
  ordered := W.ordered
  aligned := W.aligned
  only_endpoint_room := W.room_on_link
  links_meet_only_at_branch := by
    intro e f hne u he hf
    obtain ⟨v, rfl, ha⟩ := W.meeting_room hne he hf
    have hL := W.room_on_link e v he
    have hR := W.room_on_link f v hf
    exact ⟨congrArg W.roomSite hL, hL.symm.trans hR, ha⟩

def physical (T : ℕ) (hT : 0 < T) : ProtectedNetworkLayout (Room n) (Link n) (T : ℤ) :=
  W.skeleton.place T hT

end TwoSidedCohortComb
end ContinuousRectangleTilings


