-- Prove2me | Theorems.hex_95.hex_ee.Thm_ContinuousRectangleTilings_literalEndpoint_signed_edge_sum
-- name    : ContinuousRectangleTilings.literalEndpoint_signed_edge_sum
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T04:52:51.710629+00:00
-- url     : https://prove2.me/theorems/95eed651-4c88-57cf-bd66-154fb8628c26
-- title:
--   Signed edge balance on a literal endpoint run
-- statement:
--   In a regulated coarse-box family, let the owners be invariant in the normal direction along the relocation hull. For either literal endpoint run and either sign, the sum of all signed routed edge contributions to any given owner is precisely the signed actual carrier vector of that owner in the endpoint run.
-- source:
--   Lean project Theorems/RectangleTilingsSignedPositiveCorrections.lean, lines 23–89.

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_48.hex_3d.Def_RectangleTilingsSignedPositiveCorrections
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_e5.hex_77.Def_RectangleTilingsCompactRelocation
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Independent endpoint and sign choices for positive relocation corrections

For a leftward move, the same two literal endpoint intervals occur with
opposite transfer signs.  Endpoint geometry and transfer sign are separate
parameters throughout this module.
-/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ContinuousRectangleTilings.literalEndpoint_signed_edge_sum {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} (M : ℕ) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 4) (i : Fin 4) (D : ℕ) (hD : 0 < D) (hMd : M ∣ D)
    (hB : ∀ j, B.lower j ≤ B.upper j) (endpoint negative : Bool)
    (hstable : NormalOwnerInvariant F x (compactRelocationHull B i D) i)
    (T : CommonIntervalOwnerRouting F x P (compactRelocationHull B i D) i
      (fun E : CommonIntervalSlot F x (compactRelocationHull B i D) i => E.val))
    (H : HalfOpenLatticeBox 4) :
    let run := compactRelocationRun B i D endpoint
    let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) (run.lower i) D hMd
    let V := CommonIntervalSlot F x (compactRelocationHull B i D) i
    (∑ e : V × V, faceOwnerCharge e.2.val e.1.val H (Φ (signedRunTransfer negative (T.weight e.1 e.2)))) =
      signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells run) H) := by sorry
