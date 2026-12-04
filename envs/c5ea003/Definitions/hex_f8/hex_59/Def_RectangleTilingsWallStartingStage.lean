-- Prove2me | Definitions.hex_f8.hex_59.Def_RectangleTilingsWallStartingStage
-- name    : RectangleTilingsWallStartingStage
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:52:00.44171+00:00
-- url     : https://prove2.me/theorems/f859f060-88de-59d9-8b27-a37e17f85cdd
-- title:
--   RectangleTilingsWallStartingStage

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
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_93.hex_4d.Def_RectangleTilingsFixedWindowExportSelectors
import Definitions.hex_39.hex_e9.Def_RectangleTilingsStartingColumnCollarCore
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Compile the two physical starting collars with their real wall bounds intact. -/
set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

open ProjectedArray

 def certifyDirectCut {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (C : StartingColumnCollar) (upper scale height : ℕ) (start cut : ℤ)
    (hCut : start ≤ cut ∧ cut ≤ start + (height : ℤ))
    (ports : Finset (Site 4)) (S : LiteralMoviePorts M movie (start + (height : ℤ)) upper 2 true ports)
    (hPorts : ports ⊆ literalTailRegion movie cut (start + (height : ℤ)) C.directBase)
    (hBelow : FiniteRegionTiling P (literalPrefixRegion movie start cut C.directCore))
    (hAbove : FiniteRegionTiling P (literalTailRegion movie cut (start + (height : ℤ)) C.directBase \ ports)) :
    LiteralCohortStageCertificate P M movie scale upper 2 start cut height C.directBase C.directInput
      (Fin.elim0 : Fin 0 → Atom P) := by
  let front := (cut - start).toNat
  let rear := (start + (height : ℤ) - cut).toNat
  have hF : (front : ℤ) = cut - start := Int.toNat_of_nonneg (sub_nonneg.mpr hCut.1)
  have hR : (rear : ℤ) = start + (height : ℤ) - cut := Int.toNat_of_nonneg (sub_nonneg.mpr hCut.2)
  have hCut' : start + (front : ℤ) = cut := by omega
  have hSum : front + rear = height := by omega
  have hCore : C.directBase \ C.directInput = C.directCore := by
    change C.directBase \ (C.directBase \ C.directCore) = _
    rw [sdiff_sdiff_right_self]
    exact Finset.inter_eq_right.mpr C.directCore_subset
  have hRow : arrayRowBase movie scale (Fin.elim0 : Fin 0 → Atom P) = ∅ := by
    simp [arrayRowBase]
  have hUpper : FiniteRegionTiling P (extrudedRegion movie (start + (front : ℤ)) rear (C.directBase \ ∅) \ ports) := by
    rw [hCut', Finset.sdiff_empty]
    exact hAbove
  have hLower : FiniteRegionTiling P (extrudedRegion movie start front (C.directBase \ C.directInput)) := by
    rw [hCore]
    exact hBelow
  have hPort' : ports ⊆ extrudedRegion movie (start + (front : ℤ)) rear (C.directBase \ ∅) := by
    rw [hCut', Finset.sdiff_empty]
    exact hPorts
  have hOuter : FiniteRegionTiling P (extrudedRegion movie start (front + rear) (C.directBase \ C.directBase)) := by
    rw [sdiff_self]
    change FiniteRegionTiling P (extrudedRegion movie start (front + rear) ∅)
    have hEmpty : extrudedRegion movie start (front + rear) ∅ = ∅ := by
      ext x
      simp [mem_extrudedRegion]
    rw [hEmpty]
    exact FiniteRegionTiling.empty _
  have hTile := networkPrefix_assemble_with_exports movie start front rear C.directBase C.directBase
    C.directInput ∅ ports Finset.Subset.rfl Finset.sdiff_subset (Finset.empty_subset _) hPort' hOuter hLower hUpper
  rw [hSum, hCut'] at hTile
  refine ⟨hCut, Finset.sdiff_subset, by rw [hRow]; exact Finset.empty_subset _, fun j => Fin.elim0 j,
    fun j => Fin.elim0 j, ports, S, ?_, ?_⟩
  · simpa only [hRow, Finset.sdiff_empty] using hPorts
  · simpa only [hRow] using hTile



end ContinuousRectangleTilings.StartingColumnCollar


