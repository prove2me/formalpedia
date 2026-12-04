-- Prove2me | Definitions.hex_d5.hex_21.Def_RectangleTilingsStartingCollarArrayCharge
-- name    : RectangleTilingsStartingCollarArrayCharge
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:46:10.893801+00:00
-- url     : https://prove2.me/theorems/d5214c70-d249-5626-9bc0-32faf3be0fe7
-- title:
--   RectangleTilingsStartingCollarArrayCharge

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_39.hex_e9.Def_RectangleTilingsStartingColumnCollarCore
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_52.hex_f7.Def_RectangleTilingsNetworkPeriodNeutral
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The direct starting collar leaves array charge and event height unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

open ProjectedArray

/-- The removed collar footprint has zero auxiliary period charge.
The already selected output array inventory can therefore stay at
its literal anchors and heights after splitting off the direct collar. -/
theorem remainingG_periodCharge_eq (C : StartingColumnCollar) (M : ℕ+)
    (hPeriod : ∀ k, (M : ℕ) ∣ C.collarWidth k)
    (hY : C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1)
    (hZ : C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    finiteRegionCharge (periodPalette M) C.remainingG =
      finiteRegionCharge (periodPalette M) C.original.gTerminal := by
  have hNonnegFace (k : Fin 2) (j : Fin 3) : (C.face k).lower j ≤ (C.face k).upper j := by
    apply sub_nonneg.mp
    fin_cases k <;> fin_cases j <;> simp [face, openCornerRect_width, Nat.cast_add] <;> positivity
  obtain ⟨hExtNonneg, hKNonneg, _⟩ := C.positivePiece_widths 0
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
  have hD : finiteRegionCharge (periodPalette M) C.directBase = 0 :=
    C.collar_charge_zero M hPeriod hNonnegFace (fun j => sub_nonneg.mp (hKNonneg j))
  have hExt (k : Fin 2) : FiniteRegionTiling (periodPalette M) (C.extension k).finsetCells := by
    apply (C.extension k).exists_periodBarTiling M (normal k) (fun j => sub_nonneg.mp (hExtNonneg k j))
    rw [C.extension_normal_width]
    exact Int.natCast_dvd_natCast.mpr (hPeriod k)
  have hDisj : Disjoint (C.extension 0).finsetCells (C.extension 1).finsetCells :=
    (C.faces_disjoint (show (0 : Fin 2) ≠ 1 by decide)).mono (C.extension_subset_face 0)
      (C.extension_subset_face 1)
  have hCore : finiteRegionCharge (periodPalette M) C.directCore = 0 :=
    ((hExt 0).union (hExt 1) hDisj).charge_eq_zero
  have hInput : finiteRegionCharge (periodPalette M) C.directInput = 0 := by
    change finiteRegionCharge (periodPalette M) (C.directBase \ C.directCore) = 0
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ C.directCore_subset, hD, hCore, sub_zero]
  have hd : Disjoint C.directInput C.remainingG :=
    C.directBase_disjoint_remainingG.mono_left Finset.sdiff_subset
  rw [← C.directInput_union_remainingG hY hZ,
    finiteRegionCharge_union _ _ _ hd, hInput, zero_add]



end ContinuousRectangleTilings.StartingColumnCollar


