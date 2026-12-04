-- Prove2me | Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
-- name    : RectangleTilingsArrayMovieReflection
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:34:25.189486+00:00
-- url     : https://prove2.me/theorems/5200e10e-cdef-5ef8-bb91-866c42590096
-- title:
--   RectangleTilingsArrayMovieReflection

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins

/-! Reflecting a full movie stage retains the exact array carrier keys. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray

namespace ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

/-- Reflection changes only the local movie height of an atom. -/
def reflectHeight (A : ArrayBoundary P movie scale) (H : ℕ) : ArrayBoundary P movie scale :=
  { A with height := fun p => H - A.height p }

theorem reflectHeight_fits {A : ArrayBoundary P movie scale} {H : ℕ} {base : Finset (Site 3)}
    (hA : A.Fits base H) : (A.reflectHeight H).Fits base H :=
  fun p hp => ⟨Nat.sub_le _ _, (hA p hp).2⟩

theorem reflectHeight_below (A : ArrayBoundary P movie scale) {base : Finset (Site 3)}
    (c start : ℤ) (H : ℕ) (hA : A.Fits base H) :
    (A.reflectHeight H).below (c - (start + (H : ℤ))) = reflectRegion movie c (A.above start H) := by
  unfold below above arrayInputPrefix arrayOutputTail
  rw [reflectRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro p hp
  have h := (hA p hp).1
  rw [reflectRegion_movie_extruded]
  change extrudedRegion movie (c - (start + (H : ℤ))) (H - A.height p)
      (arrayFootprint movie (A.atom p) scale).finsetCells =
    extrudedRegion movie (c - (start + (A.height p : ℤ) + ((H - A.height p : ℕ) : ℤ)))
      (H - A.height p) (arrayFootprint movie (A.atom p) scale).finsetCells
  rw [Nat.cast_sub h]
  congr 1
  ring

theorem reflectHeight_above (A : ArrayBoundary P movie scale) {base : Finset (Site 3)}
    (c start : ℤ) (H : ℕ) (hA : A.Fits base H) :
    (A.reflectHeight H).above (c - (start + (H : ℤ))) H = reflectRegion movie c (A.below start) := by
  unfold above below arrayInputPrefix arrayOutputTail
  rw [reflectRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro p hp
  have h := (hA p hp).1
  rw [reflectRegion_movie_extruded]
  change extrudedRegion movie (c - (start + (H : ℤ)) + ((H - A.height p : ℕ) : ℤ)) (H - (H - A.height p))
      (arrayFootprint movie (A.atom p) scale).finsetCells =
    extrudedRegion movie (c - (start + (A.height p : ℤ))) (A.height p)
      (arrayFootprint movie (A.atom p) scale).finsetCells
  rw [Nat.sub_sub_self h, Nat.cast_sub h]
  congr 1
  ring

theorem PhaseMatched.reflectHeight {A B : ArrayBoundary P movie scale} {M H K : ℕ}
    {base : Finset (Site 3)} (h : A.PhaseMatched M B) (hA : A.Fits base H) (hB : B.Fits base K)
    (hLength : Nat.ModEq M H K) : (A.reflectHeight H).PhaseMatched M (B.reflectHeight K) := by
  refine ⟨h.1, fun p hp => ?_⟩
  exact hLength.sub (hA p hp).1 (hB p (h.1 ▸ hp)).1 (h.2 p hp)

end ArrayBoundary

namespace PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}
  {A B : ArrayBoundary P movie scale} {reserve : Finset (Site 4)} {start : ℤ} {H : ℕ}

/-- Both boundary roles and the literal reserve are reflected. -/
theorem reflect (S : PositiveArrayStage base A B reserve start H) (c : ℤ) :
    PositiveArrayStage base (B.reflectHeight H) (A.reflectHeight H) (reflectRegion movie c reserve)
      (c - (start + (H : ℤ))) H := by
  have hIn := B.reflectHeight_below c start H S.outputFits
  have hOut := A.reflectHeight_above c start H S.inputFits
  refine ⟨ArrayBoundary.reflectHeight_fits S.outputFits, ArrayBoundary.reflectHeight_fits S.inputFits, ?_, ?_, ?_, ?_⟩
  · rw [← reflectRegion_movie_extruded]
    exact reflectRegion_subset movie c S.reserveSubset
  · rw [hIn, hOut]
    exact reflectRegion_disjoint movie c S.boundaryDisjoint.symm
  · rw [hIn, hOut, ← reflectRegion_union, Finset.union_comm]
    exact reflectRegion_disjoint movie c S.reserveDisjoint
  · rw [hIn, hOut, ← reflectRegion_union, ← reflectRegion_movie_extruded, ← reflectRegion_union]
    rw [← reflectRegion_sdiff]
    simpa only [Finset.union_comm (B.above start H) (A.below start)] using S.positive.reflect movie c

end PositiveArrayStage

end ContinuousRectangleTilings.ProjectedArray


