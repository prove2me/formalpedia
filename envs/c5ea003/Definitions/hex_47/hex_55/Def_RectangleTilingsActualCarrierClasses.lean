-- Prove2me | Definitions.hex_47.hex_55.Def_RectangleTilingsActualCarrierClasses
-- name    : RectangleTilingsActualCarrierClasses
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:53:24.925484+00:00
-- url     : https://prove2.me/theorems/4755aa0f-fcf6-53bf-a333-be97310ec034
-- title:
--   RectangleTilingsActualCarrierClasses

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_e3.hex_96.Def_RectangleTilingsActualMarkProfiles
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Uniform actual carrier intersections on refined anchor classes

The geometric refinement cuts at the indices of the two coarse interval
endpoints and their successors. A nonsingleton index class cannot contain
a partial one-step fringe. Intersections therefore retain fixed fringes
on stationary axes and full grid steps on genuinely variable axes.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def carrierEndpointCuts (origin mesh lower upper : ℤ) : Finset ℤ :=
  { (lower - origin) / mesh, (lower - origin) / mesh + 1,
    (upper - origin) / mesh, (upper - origin) / mesh + 1 }

theorem anchorIntervalRank_compare (cuts : Finset ℤ) {n m : ℤ}
    (heq : anchorIntervalRank cuts n = anchorIntervalRank cuts m)
    {a : ℤ} (ha : a ∈ cuts) : a ≤ n ↔ a ≤ m := by
  have hp : anchorIntervalProfile (fun _ : Fin 1 => cuts) (fun _ => n) =
      anchorIntervalProfile (fun _ : Fin 1 => cuts) (fun _ => m) := by
    funext i
    apply Fin.ext
    exact heq
  exact anchorIntervalProfile_compare _ hp (0 : Fin 1) ha

private theorem rank_isolates_endpoint (cuts : Finset ℤ) {n m q : ℤ}
    (heq : anchorIntervalRank cuts n = anchorIntervalRank cuts m)
    (hq : q ∈ cuts) (hq1 : q + 1 ∈ cuts) (hn : n = q) : m = q := by
  have h₁ := anchorIntervalRank_compare cuts heq hq
  have h₂ := anchorIntervalRank_compare cuts heq hq1
  omega

theorem grid_floor_bounds (origin mesh a : ℤ) (hmesh : 0 < mesh) :
    origin + ((a - origin) / mesh) * mesh ≤ a ∧
      a < origin + ((a - origin) / mesh + 1) * mesh := by
  have hlo := (Int.le_ediv_iff_mul_le hmesh).mp (le_rfl : (a - origin) / mesh ≤ (a - origin) / mesh)
  have hhi := (Int.ediv_lt_iff_lt_mul hmesh).mp
    (show (a - origin) / mesh < (a - origin) / mesh + 1 by omega)
  constructor <;> nlinarith

/-- Exact one-dimensional fringe lemma. If an endpoint-refined class has
two different indices, any nonempty intersection forces the whole grid
step to lie inside the coarse interval at every index of that class. -/
theorem full_step_intersection_profile_uniform (origin mesh lower upper : ℤ)
    (hmesh : 0 < mesh) {n m : ℤ} (hne : n ≠ m)
    (hprofile : anchorIntervalRank (carrierEndpointCuts origin mesh lower upper) n =
      anchorIntervalRank (carrierEndpointCuts origin mesh lower upper) m)
    (hoverlap : ∃ z : ℤ, origin + n * mesh ≤ z ∧ z < origin + (n + 1) * mesh ∧
      lower ≤ z ∧ z < upper) :
    ∀ p : ℤ, anchorIntervalRank (carrierEndpointCuts origin mesh lower upper) p =
      anchorIntervalRank (carrierEndpointCuts origin mesh lower upper) n →
      lower ≤ origin + p * mesh ∧ origin + (p + 1) * mesh ≤ upper := by
  let qa := (lower - origin) / mesh
  let qb := (upper - origin) / mesh
  have hqa : qa ∈ carrierEndpointCuts origin mesh lower upper := by simp [qa, carrierEndpointCuts]
  have hqa1 : qa + 1 ∈ carrierEndpointCuts origin mesh lower upper := by simp [qa, carrierEndpointCuts]
  have hqb : qb ∈ carrierEndpointCuts origin mesh lower upper := by simp [qb, carrierEndpointCuts]
  have hqb1 : qb + 1 ∈ carrierEndpointCuts origin mesh lower upper := by simp [qb, carrierEndpointCuts]
  have hboundsA := grid_floor_bounds origin mesh lower hmesh
  have hboundsB := grid_floor_bounds origin mesh upper hmesh
  change origin + qa * mesh ≤ lower ∧ lower < origin + (qa + 1) * mesh at hboundsA
  change origin + qb * mesh ≤ upper ∧ upper < origin + (qb + 1) * mesh at hboundsB
  have hnqa : n ≠ qa := by
    intro heq
    have hm := rank_isolates_endpoint _ hprofile hqa hqa1 heq
    exact hne (heq.trans hm.symm)
  have hnqb : n ≠ qb := by
    intro heq
    have hm := rank_isolates_endpoint _ hprofile hqb hqb1 heq
    exact hne (heq.trans hm.symm)
  obtain ⟨z, hnz, hzn, haz, hzb⟩ := hoverlap
  have hqa_n : qa < n := by
    by_contra hbad
    have hstep := mul_le_mul_of_nonneg_right (show n + 1 ≤ qa by omega) hmesh.le
    nlinarith
  have hn_qb : n < qb := by
    by_contra hbad
    have hstep := mul_le_mul_of_nonneg_right (show qb + 1 ≤ n by omega) hmesh.le
    nlinarith
  intro p hp
  have hcmpA := anchorIntervalRank_compare _ hp hqa1
  have hcmpB := anchorIntervalRank_compare _ hp hqb
  have hap : qa + 1 ≤ p := by omega
  have hpb : p + 1 ≤ qb := by omega
  have hmulA := mul_le_mul_of_nonneg_right hap hmesh.le
  have hmulB := mul_le_mul_of_nonneg_right hpb hmesh.le
  constructor <;> nlinarith

namespace AlignedAnchorClass

variable {d : ℕ} (C : AlignedAnchorClass d)

def zeroIndex : Offset C.count := fun i => ⟨0, (C.count i).property⟩

def indexVector (t : Offset C.count) : Site d := fun i => ((t i).val : ℤ)

def incidenceCuts (D : HalfOpenLatticeBox d) (i : Fin d) : Finset ℤ :=
  carrierEndpointCuts (C.origin i) (C.step i : ℤ) (D.lower i) (D.upper i)

/-- The extra geometric endpoint refinement, beyond the actual mark
profile. It isolates every possible partial one-step intersection. -/
def RefinesIncidence (D : HalfOpenLatticeBox d) : Prop :=
  ∀ t : Offset C.count, anchorIntervalProfile (C.incidenceCuts D) (C.indexVector t) =
    anchorIntervalProfile (C.incidenceCuts D) 0

theorem incidence_rank_eq {D : HalfOpenLatticeBox d} (hrefine : C.RefinesIncidence D)
    (t : Offset C.count) (i : Fin d) :
    anchorIntervalRank (C.incidenceCuts D i) ((t i).val : ℤ) =
      anchorIntervalRank (C.incidenceCuts D i) 0 := by
  exact congrArg Fin.val (congrFun (hrefine t) i)

theorem variable_axis_covered {D : HalfOpenLatticeBox d} (hrefine : C.RefinesIncidence D)
    (i : Fin d) (hcount : 1 < (C.count i : ℕ)) (t₀ : Offset C.count)
    (hoverlap : ∃ z : ℤ, C.copyAnchor t₀ i ≤ z ∧ z < C.copyAnchor t₀ i + (C.fringe i : ℤ) ∧
      D.lower i ≤ z ∧ z < D.upper i) :
    ∀ t : Offset C.count, D.lower i ≤ C.copyAnchor t i ∧
      C.copyAnchor t i + (C.fringe i : ℤ) ≤ D.upper i := by
  have hfull : C.fringe i = C.step i := by
    rcases C.stationary_or_full i with hone | hfull
    · omega
    · exact hfull
  have hmesh : 0 < (C.step i : ℤ) := by exact_mod_cast (C.step i).property
  let n : ℤ := ((t₀ i).val : ℤ)
  let one : Offset C.count := Function.update C.zeroIndex i ⟨1, hcount⟩
  have hnrank := C.incidence_rank_eq hrefine t₀ i
  have h1rank : anchorIntervalRank (C.incidenceCuts D i) 1 =
      anchorIntervalRank (C.incidenceCuts D i) 0 := by
    simpa only [one, Function.update_self] using C.incidence_rank_eq hrefine one i
  have hoverlap' : ∃ z : ℤ, C.origin i + n * (C.step i : ℤ) ≤ z ∧
      z < C.origin i + (n + 1) * (C.step i : ℤ) ∧ D.lower i ≤ z ∧ z < D.upper i := by
    obtain ⟨z, hlo, hhi, hDlo, hDhi⟩ := hoverlap
    change C.origin i + n * (C.step i : ℤ) ≤ z at hlo
    change z < C.origin i + n * (C.step i : ℤ) + (C.fringe i : ℤ) at hhi
    rw [hfull] at hhi
    exact ⟨z, hlo, by nlinarith, hDlo, hDhi⟩
  have huniform : ∀ p : ℤ, anchorIntervalRank (C.incidenceCuts D i) p =
      anchorIntervalRank (C.incidenceCuts D i) n →
      D.lower i ≤ C.origin i + p * (C.step i : ℤ) ∧
        C.origin i + (p + 1) * (C.step i : ℤ) ≤ D.upper i := by
    by_cases hn0 : (t₀ i).val = 0
    · apply full_step_intersection_profile_uniform (C.origin i) (C.step i : ℤ)
        (D.lower i) (D.upper i) hmesh (n := n) (m := 1) (by dsimp [n]; omega)
        (hnrank.trans h1rank.symm) hoverlap'
    · exact full_step_intersection_profile_uniform (C.origin i) (C.step i : ℤ)
        (D.lower i) (D.upper i) hmesh (n := n) (m := 0) (by dsimp [n]; omega) hnrank hoverlap'
  intro t
  have ht := huniform ((t i).val : ℤ) ((C.incidence_rank_eq hrefine t i).trans hnrank.symm)
  change D.lower i ≤ C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) ∧
    C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ) ≤ D.upper i
  rw [hfull]
  constructor <;> nlinarith























def chartIncidenceCuts (chart : Finset (HalfOpenLatticeBox d)) (i : Fin d) : Finset ℤ :=
  chart.biUnion (fun D => C.incidenceCuts D i)

def RefinesChartIncidence (chart : Finset (HalfOpenLatticeBox d)) : Prop :=
  ∀ t : Offset C.count, anchorIntervalProfile (C.chartIncidenceCuts chart) (C.indexVector t) =
    anchorIntervalProfile (C.chartIncidenceCuts chart) 0

theorem refinesIncidence_of_chart {chart : Finset (HalfOpenLatticeBox d)}
    (hrefine : C.RefinesChartIncidence chart) {D : HalfOpenLatticeBox d} (hD : D ∈ chart) :
    C.RefinesIncidence D := by
  intro t
  funext i
  apply Fin.ext
  change ((C.incidenceCuts D i).filter (fun q => q ≤ C.indexVector t i)).card =
    ((C.incidenceCuts D i).filter (fun q => q ≤ (0 : Site d) i)).card
  congr 1
  apply Finset.filter_congr
  intro q hq
  exact anchorIntervalProfile_compare (C.chartIncidenceCuts chart) (hrefine t) i
    (Finset.mem_biUnion.mpr ⟨D, hD, hq⟩)









end AlignedAnchorClass

end ContinuousRectangleTilings


