-- Prove2me | Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
-- name    : RectangleTilingsCapDirectShell
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:42:42.301949+00:00
-- url     : https://prove2.me/theorems/585aeb16-e89e-5e1a-b648-6211c6e9f67a
-- title:
--   RectangleTilingsCapDirectShell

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_41.hex_c2.Def_RectangleTilingsRunCapPrimitives
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge

/-! Read direct cap shells from their independently chosen positive fills. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem periodPalette_charge_nested_periodicShell (M : ℕ+)
    (outer inner : HalfOpenLatticeBox 3) (hNested : inner.IsNestedIn outer)
    (hInner : ∃ j, (M : ℤ) ∣ inner.upper j - inner.lower j)
    (hOuter : ∃ j, (M : ℤ) ∣ outer.upper j - outer.lower j) :
    finiteRegionCharge (periodPalette M) (outer.finsetCells \ inner.finsetCells) = 0 := by
  obtain ⟨i, hi⟩ := hInner
  obtain ⟨j, hj⟩ := hOuter
  have hIn := (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M
    (periodPalette_side_dvd M) inner (fun k => (hNested k).2.1) i hi
  have hOut := (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M
    (periodPalette_side_dvd M) outer
    (fun k => (hNested k).1.trans ((hNested k).2.1.trans (hNested k).2.2)) j hj
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hNested.finsetCells_subset, hIn, hOut, sub_zero]

/-- A positive cap shell with periodic inner and outer charges contributes
an exact direct piece to the joint cap, with no source labels. -/
def CapCollarPrimitives.of_periodicShell {P : Finset (Box 4)} {M : ℕ+}
    {movie : Fin 4} {start : ℤ} {height : ℕ} {radius space : ℤ}
    (outer inner : HalfOpenLatticeBox 3) (hNested : inner.IsNestedIn outer)
    (hInner : ∃ j, (M : ℤ) ∣ inner.upper j - inner.lower j)
    (hOuter : ∃ j, (M : ℤ) ∣ outer.upper j - outer.lower j)
    (hTile : FiniteRegionTiling P (extrudedRegion movie start height (outer.finsetCells \ inner.finsetCells))) :
    CapCollarPrimitives P M movie start height radius space outer inner :=
  CapCollarPrimitives.of_directShell outer inner hTile
    (periodPalette_charge_nested_periodicShell M outer inner hNested hInner hOuter)

@[simp] theorem CapCollarPrimitives.of_periodicShell_count {P : Finset (Box 4)} {M : ℕ+}
    {movie : Fin 4} {start : ℤ} {height : ℕ} {radius space : ℤ}
    (outer inner : HalfOpenLatticeBox 3) (hNested : inner.IsNestedIn outer)
    (hInner : ∃ j, (M : ℤ) ∣ inner.upper j - inner.lower j)
    (hOuter : ∃ j, (M : ℤ) ∣ outer.upper j - outer.lower j)
    (hTile : FiniteRegionTiling P (extrudedRegion movie start height (outer.finsetCells \ inner.finsetCells))) :
    (CapCollarPrimitives.of_periodicShell (M := M) (radius := radius) (space := space) outer inner hNested
      hInner hOuter hTile).count = 0 := rfl

end ContinuousRectangleTilings


