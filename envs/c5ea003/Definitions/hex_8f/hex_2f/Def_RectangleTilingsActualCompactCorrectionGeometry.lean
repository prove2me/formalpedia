-- Prove2me | Definitions.hex_8f.hex_2f.Def_RectangleTilingsActualCompactCorrectionGeometry
-- name    : RectangleTilingsActualCompactCorrectionGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:01:44.719174+00:00
-- url     : https://prove2.me/theorems/8f2f5bee-c98e-566b-b5f8-ee6efba4fc1b
-- title:
--   RectangleTilingsActualCompactCorrectionGeometry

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
import Definitions.hex_9e.hex_f3.Def_RectangleTilingsActualCompactFamilyPlacement
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_ee.hex_c1.Def_RectangleTilingsSignedPalettes
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_17.hex_59.Def_RectangleTilingsProtectedCorePlacement
import Definitions.hex_e5.hex_77.Def_RectangleTilingsCompactRelocation
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_6a.hex_3c.Def_RectangleTilingsActualPaletteCapacity
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-!
# Actual compact correction routing geometry

Every nonzero move is in a genuinely free stratum coordinate. Its sweep
has invariant actual normal-owner intervals, and its common routing slots
are bounded by the original component's radius-three actual atlas. These
are consequences of the real private placement rather than routing inputs.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem ProtectedCoreRelocation.move_base_width {M : ℕ}
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot)
    (i j : Fin 4) :
    (T.move i).base.upper j - (T.move i).base.lower j = B.upper j - B.lower j := by
  have hs := congrArg (fun D : HalfOpenLatticeBox 4 => D.upper j - D.lower j) (T.source i)
  dsimp only at hs
  have he : (T.move i).base.upper j - (T.move i).base.lower j =
      (T.move i).source.upper j - (T.move i).source.lower j := by
    cases hf : (T.move i).forward
    · simp only [SignedCompactMove.source, hf, Bool.false_eq_true, if_false,
        HalfOpenLatticeBox.translate, Pi.add_apply]
      ring
    · simp only [SignedCompactMove.source, hf, if_true]
  rw [he, hs]
  simp only [signedCompactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply]
  ring

theorem ProtectedCoreRelocation.move_base_nested {M : ℕ}
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot)
    (hB : B.IsNestedIn stratum) (i : Fin 4) : (T.move i).base.IsNestedIn stratum := by
  cases hf : (T.move i).forward
  · have h : (T.move i).target.IsNestedIn stratum :=
      (T.target i).symm ▸ signedCompactPaletteStage_nested B stratum T.shift hB T.nested (i.val + 1)
    simpa only [SignedCompactMove.target, hf, Bool.false_eq_true, if_false] using h
  · have h : (T.move i).source.IsNestedIn stratum :=
      (T.source i).symm ▸ signedCompactPaletteStage_nested B stratum T.shift hB T.nested i.val
    simpa only [SignedCompactMove.source, hf, if_true] using h

namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}



theorem move_base_near (T : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (i : Fin 4) : ∀ z ∈ (T.placement.move i).base.cells,
      CoordinateDistLE (3 * F.scale) z B.lower := by
  intro z hz
  apply T.stratum.near z
  intro j
  have hn := T.placement.move_base_nested T.stratum.nested i j
  exact ⟨hn.1.trans (hz j).1, (hz j).2.trans_le hn.2.2⟩

theorem move_commonSlots_card_le
    (T : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (i : Fin 4) (hpos : ∀ j, B.lower j < B.upper j) :
    Fintype.card (CommonIntervalSlot F x (T.placement.move i).hull (T.placement.move i).axis) ≤
      actualCoarseChartBound 4 3 := by
  apply compactRelocation_commonSlots_card_le F x (T.placement.move i).base
    (T.placement.move i).axis (T.placement.move i).distance 3 B.lower
  · have he := T.placement.move_base_width i (T.placement.move i).axis
    have hp := hpos (T.placement.move i).axis
    omega
  · exact T.move_base_near i



end ActualPrivateCompactComponent

end ContinuousRectangleTilings


