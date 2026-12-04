-- Prove2me | Theorems.hex_f4.hex_48.Thm_ContinuousRectangleTilings_nativeFirst_phaseSlice_to_moviePrisms
-- name    : ContinuousRectangleTilings.nativeFirst_phaseSlice_to_moviePrisms
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:02:37.588486+00:00
-- url     : https://prove2.me/theorems/f4482f4d-25ff-5371-b018-32967d736903
-- title:
--   Lifting a native-first phase slice to movie prisms
-- statement:
--   At an aligned period slice of the native phase spine, if the planar exterior is connected and nonempty, then the extruded movie-prism exterior is connected and nonempty. Its obstacles are exactly the prisms of native boxes that span the whole active period block.
-- source:
--   Lean project Theorems/RectangleTilingsNativePhaseSliceReadback.lean, lines 61–128. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_6c.hex_b6.Def_RectangleTilingsPrismConnectivity
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The native normal-zero construction uses the literal lateral order
of the movie processor. Its planar paths lift to the exact slot products. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open TerminalEscapes
open scoped Classical

theorem ContinuousRectangleTilings.nativeFirst_phaseSlice_to_moviePrisms {ι : Type}
    (A : HalfOpenLatticeBox 3) (axis : Fin 3) (f : Fin 2 ≃ Fin 2)
    (I : Finset ι) (W : ι → HalfOpenLatticeBox 3) (M : ℕ+)
    (z time : ℤ) (height : ℕ) (hHeight : 0 < height)
    (hPhase : ∀ r ∈ I, (W r).upper 0 ≡ z [ZMOD (M : ℤ)]) :
    let e := phaseNativeFirstEquiv axis f
    let native := fun r => (W r).reindex e.symm
    let active := I.filter fun r => (native r).lower axis ≤ z ∧ z + (M : ℤ) ≤ (native r).upper axis
    let base := tailLatticeBox (A.reindex e)
    let planar := base.cells \ {p | liftSite z p ∈ I.biUnion (fun r => (W r).finsetCells)}
    RegionPathConnected LatticeUnitAdjacent planar → planar.Nonempty →
    let ambient := tailPrismBox time height (phaseLateralBox A axis f)
    let blocks := active.biUnion (fun r => (tailPrismBox time height (phaseLateralBox (native r) axis f)).finsetCells)
    RegionPathConnected LatticeUnitAdjacent (ambient.cells \ (blocks : Set (Site 3))) ∧
      (ambient.finsetCells \ blocks).Nonempty := by sorry
