-- Prove2me | Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
-- name    : RectangleTilingsScheduledRunReserves
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:08:10.976648+00:00
-- url     : https://prove2.me/theorems/a1277698-770b-58be-867a-7ae42a26c669
-- title:
--   RectangleTilingsScheduledRunReserves

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! Literal reservation geometry for the complete family of scheduled runs. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings

/-- The maximal movie interval of a whole band together with an adjoining cap. -/
def runBandLower (A : HalfOpenLatticeBox 4) (movie : Fin 4) (bottom : ℕ) (band : EventInterval) : ℤ :=
  if band.lower = A.lower movie + (bottom : ℤ) then A.lower movie else band.lower

def runBandUpper (A : HalfOpenLatticeBox 4) (movie : Fin 4) (top : ℕ) (band : EventInterval) : ℤ :=
  if band.upper = A.upper movie - (top : ℤ) then A.upper movie else band.upper

theorem runBand_width (A : HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top : ℕ) (band : EventInterval) :
    runBandUpper A movie top band - runBandLower A movie bottom band ≤
      ((band.width + bottom + top : ℕ) : ℤ) := by
  have h := band.width_cast
  unfold runBandLower runBandUpper
  push_cast
  split <;> split <;> omega

theorem runBands_ordered (A : HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top : ℕ)
    (B C : EventInterval) (hB : B.upper ≤ A.upper movie - (top : ℤ))
    (hC : A.lower movie + (bottom : ℤ) ≤ C.lower) (h : B.upper < C.lower)
    (hB₁ : A.lower movie + (bottom : ℤ) ≤ B.lower) (hC₂ : C.upper ≤ A.upper movie - (top : ℤ)) :
    runBandUpper A movie top B < runBandLower A movie bottom C := by
  have hoB := B.ordered
  have hoC := C.ordered
  have hl : C.lower ≠ A.lower movie + (bottom : ℤ) := by omega
  have hu : B.upper ≠ A.upper movie - (top : ℤ) := by omega
  simpa [runBandLower, runBandUpper, hl, hu] using h



/-- A literal long-run reserve with bounded transverse expansion. Its
normal interval is the unchanged original long interval. -/
structure ScheduledRunReserve (A B W : HalfOpenLatticeBox 4) (movie normal : Fin 4)
    (bottom top expansion : ℕ) (band : EventInterval) : Prop where
  in_ambient : W.IsNestedIn A
  contains_hole : B.IsNestedIn W
  movie_window : W.lower movie = directionalRunWindowLower A B movie band ∧
    W.upper movie = directionalRunWindowUpper A B movie band
  in_band : runBandLower A movie bottom band ≤ W.lower movie ∧ W.upper movie ≤ runBandUpper A movie top band
  normal_exact : W.lower normal = B.lower normal ∧ W.upper normal = B.upper normal
  transverse_width : ∀ j ≠ movie, j ≠ normal → W.upper j - W.lower j ≤ (expansion : ℤ)

theorem ScheduledRunReserve.transverse_expansion {A B W : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {bottom top expansion : ℕ} {band : EventInterval}
    (R : ScheduledRunReserve A B W movie normal bottom top expansion band) :
    ∀ j ≠ movie, B.lower j - W.lower j ≤ (expansion : ℤ) ∧
      W.upper j - B.upper j ≤ (expansion : ℤ) := by
  intro j hj
  by_cases he : j = normal
  · subst j
    rw [R.normal_exact.1, R.normal_exact.2]
    simp
  · have hw := R.transverse_width j hj he
    obtain ⟨h₁, h₂, h₃⟩ := R.contains_hole j
    exact ⟨by omega, by omega⟩

/-- Within a short band, the true separation of the physical boxes lies
on a transverse axis, even for runs with different long directions. -/
theorem ScheduledRunReserve.projected_separated_sameBand {A B C W V : HalfOpenLatticeBox 4}
    {movie first second : Fin 4} {bottom top e f clearance margin : ℕ} {band : EventInterval}
    (R : ScheduledRunReserve A B W movie first bottom top e band)
    (S : ScheduledRunReserve A C V movie second bottom top f band)
    (hB : B.lower movie < B.upper movie) (hC : C.lower movie < C.upper movie)
    (hShort : band.width + bottom + top ≤ clearance) (hGap : margin + e + f ≤ clearance)
    (hSep : B.SeparatedBy C (clearance : ℤ)) :
    (projectedLatticeBox W movie).SeparatedBy (projectedLatticeBox V movie) (margin : ℤ) := by
  let lo := runBandLower A movie bottom band
  let hi := runBandUpper A movie top band
  have hwidth : hi - lo ≤ (clearance : ℤ) :=
    (runBand_width A movie bottom top band).trans (Int.ofNat_le.mpr hShort)
  have hBIn : lo ≤ B.lower movie ∧ B.lower movie < hi ∧
      B.lower movie ≤ B.lower movie ∧ B.lower movie < B.upper movie := by
    refine ⟨R.in_band.1.trans (R.contains_hole movie).1, ?_, le_rfl, hB⟩
    exact hB.trans_le ((R.contains_hole movie).2.2.trans R.in_band.2)
  have hCIn : lo ≤ C.lower movie ∧ C.lower movie < hi ∧
      C.lower movie ≤ C.lower movie ∧ C.lower movie < C.upper movie := by
    refine ⟨S.in_band.1.trans (S.contains_hole movie).1, ?_, le_rfl, hC⟩
    exact hC.trans_le ((S.contains_hole movie).2.2.trans S.in_band.2)
  obtain ⟨j, hj⟩ := hSep.projected_of_shortMovieBand movie lo hi _ _ hwidth hBIn hCIn
  have hDecr : ((margin : ℤ) + (e : ℤ) + (f : ℤ)) ≤ (clearance : ℤ) := by exact_mod_cast hGap
  have hCouple : (projectedLatticeBox B movie).SeparatedBy (projectedLatticeBox C movie)
      ((margin : ℤ) + (e : ℤ) + (f : ℤ)) := by
    refine ⟨j, ?_⟩
    rcases hj with hh | hh <;> [left; right] <;> omega
  exact hCouple.expanded_both (fun j => R.transverse_expansion _ (Fin.succAbove_ne _ _))
    (fun j => S.transverse_expansion _ (Fin.succAbove_ne _ _))



end ContinuousRectangleTilings


