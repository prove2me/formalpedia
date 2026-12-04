-- Prove2me | Definitions.hex_76.hex_0d.Def_RectangleTilingsThreeStageArrayMovie
-- name    : RectangleTilingsThreeStageArrayMovie
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:26:50.290477+00:00
-- url     : https://prove2.me/theorems/760d0856-d7b9-505a-a0f3-f237cdfab3b2
-- title:
--   RectangleTilingsThreeStageArrayMovie

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift

/-! Exact zero-phase interfaces and the three-stage array movie. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary



theorem above_eq_empty_of_height_top (A : ArrayBoundary P movie scale) (start : ℤ) (H : ℕ)
    (hTop : ∀ p ∈ A.carriers, A.height p = H) : A.above start H = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  have h := (mem_extrudedRegion _ _ _ _ _).mp hu
  have hh : u movie < start + (A.height p : ℤ) + ((H - A.height p : ℕ) : ℤ) := h.2.1
  have hl := h.1
  change start + (A.height p : ℤ) ≤ u movie at hl
  rw [hTop p hp] at hl
  rw [hTop p hp, Nat.sub_self] at hh
  omega

end ArrayBoundary

namespace PositiveArrayStage

/-- Exchange boundary metadata when the literal removed regions agree. -/
theorem changeBoundaries {A B C D : ArrayBoundary P movie scale} {R : Finset (Site 4)}
    {start : ℤ} {H : ℕ} (h : PositiveArrayStage base A B R start H)
    (hC : C.Fits base H) (hD : D.Fits base H)
    (hIn : C.below start = A.below start) (hOut : D.above start H = B.above start H) :
    PositiveArrayStage base C D R start H := by
  refine ⟨hC, hD, h.reserveSubset, ?_, ?_, ?_⟩
  · rw [hIn, hOut]
    exact h.boundaryDisjoint
  · rw [hIn, hOut]
    exact h.reserveDisjoint
  · rw [hIn, hOut]
    exact h.positive



theorem emptyOutput_of_fullHeight {A B : ArrayBoundary P movie scale} {R : Finset (Site 4)}
    {start : ℤ} {H : ℕ} (h : PositiveArrayStage base A B R start H)
    (hTop : ∀ p ∈ B.carriers, B.height p = H) :
    PositiveArrayStage base A (ArrayBoundary.empty P movie scale) R start H := by
  refine h.changeBoundaries h.inputFits (by simp [ArrayBoundary.Fits, ArrayBoundary.empty]) rfl ?_
  rw [B.above_eq_empty_of_height_top start H hTop]
  simp [ArrayBoundary.empty, ArrayBoundary.above, arrayOutputTail]



end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray


