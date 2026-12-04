-- Prove2me | Theorems.hex_e0.hex_c6.Thm_ContinuousRectangleTilings_ActualPrivateCompactComponent_positive_corrections_exact_owner_vector
-- name    : ContinuousRectangleTilings.ActualPrivateCompactComponent.positive_corrections_exact_owner_vector
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T05:06:15.132882+00:00
-- url     : https://prove2.me/theorems/e0c67ce7-9b09-5c39-8fd6-c247cefcfd8b
-- title:
--   Owner-wise charge of the positive compact corrections
-- statement:
--   For an actual private compact component, assume the positive correction regions realize the nonzero signed route weights and are empty at zero weight. At each owner box, adding their charges to the relocated packet's owner charge gives exactly the owner charge of the original geometry.
-- source:
--   Lean project Theorems/RectangleTilingsActualCompactCorrectionConservation.lean, lines 28–108. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–168).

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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_1a.hex_4b.Def_RectangleTilingsActualRunPaletteCapacity
import Definitions.hex_3e.hex_9a.Def_RectangleTilingsActualCompactCorrectionRequests
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_48.hex_3d.Def_RectangleTilingsSignedPositiveCorrections
import Definitions.hex_ee.hex_c1.Def_RectangleTilingsSignedPalettes
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_17.hex_59.Def_RectangleTilingsProtectedCorePlacement
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_6a.hex_3c.Def_RectangleTilingsActualPaletteCapacity
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_9e.hex_f3.Def_RectangleTilingsActualCompactFamilyPlacement
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Conservation after independently placing actual compact corrections

The requested positive regions may use different private slots. Their
entire actual owner vectors still sum to the same literal signed move
correction. Zero moves and zero routing weights contribute empty regions.
-/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ContinuousRectangleTilings.ActualPrivateCompactComponent.positive_corrections_exact_owner_vector
    {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hB : ∀ j, B.lower j < B.upper j)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (region : ActualCompactCorrectionRequest C → Finset (Site 4))
    (hzeroMove : ∀ i, (C.placement.move i).distance = 0 → ∀ r,
      region ⟨i, r⟩ = ∅)
    (hzeroWeight : ∀ i hD endpoint D E, (route i hD).weight D E = 0 →
      region ⟨i, endpoint, D, E⟩ = ∅)
    (hcharge : ∀ i hD endpoint D E, (route i hD).weight D E ≠ 0 → ∀ H,
      actualCarrierVector F x P (region ⟨i, endpoint, D, E⟩) H = faceOwnerCharge E.val D.val H
        (projectedRunChargeMap P (C.placement.move i).axis M (fun R hR => hM R hR (C.placement.move i).axis)
          (((C.placement.move i).endpointRun endpoint).lower (C.placement.move i).axis)
          (C.placement.move i).distance (C.placement.move_distance_dvd i)
          (signedRunTransfer (relocationEndpointSign (C.placement.move i).forward endpoint)
            ((route i hD).weight D E))))
    (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P C.packet.region H +
      (∑ r : ActualCompactCorrectionRequest C, actualCarrierVector F x P (region r) H) =
        actualCarrierVector F x P (runGeometryCells B) H := by sorry
