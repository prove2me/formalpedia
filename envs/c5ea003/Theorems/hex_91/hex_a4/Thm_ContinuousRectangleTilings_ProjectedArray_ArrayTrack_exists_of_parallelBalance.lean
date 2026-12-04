-- Prove2me | Theorems.hex_91.hex_a4.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayTrack_exists_of_parallelBalance
-- name    : ContinuousRectangleTilings.ProjectedArray.ArrayTrack.exists_of_parallelBalance
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:07:33.939892+00:00
-- url     : https://prove2.me/theorems/91a49118-4962-553d-b511-a2d7e46eac51
-- title:
--   Parallel array tracks from inventory balance
-- statement:
--   An inventory balance between the prescribed input, output and one-step height updates gives a multiset of physical tracks. The tracks realize the exact endpoint inventories and have the stated count, height bounds and neutral birth and death rows at each phase.
-- source:
--   Lean project Theorems/RectangleTilingsParallelArrayTracks.lean, lines 66–139. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192).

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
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
import Definitions.hex_a5.hex_35.Def_RectangleTilingsParallelArrayTracks
import Definitions.hex_f0.hex_52.Def_RectangleTilingsParallelArrayUpdates
import Definitions.hex_6b.hex_05.Def_RectangleTilingsParallelArrayPlan
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_de.hex_42.Def_RectangleTilingsArrayInventory
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The parallel array word uses one index per persistent physical track. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray
end ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}





section
namespace ContinuousRectangleTilings.ProjectedArray.ArrayTrack
end ContinuousRectangleTilings.ProjectedArray.ArrayTrack
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings.ProjectedArray.ArrayTrack

theorem ContinuousRectangleTilings.ProjectedArray.ArrayTrack.exists_of_parallelBalance {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (U : Multiset (Atom P)) (hU : ∀ a ∈ U, a.height < (M : ℕ))
    (hBalance : inventoryCharge M i (s.map (Atom.heightResidue M)) +
      inventoryCharge M i (U.map (fun a => (heightUpdate i a).heightResidue M)) =
      inventoryCharge M i (t.map (Atom.heightResidue M)) + inventoryCharge M i U)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ T : Multiset (ArrayTrack P),
      T.card = s.card + U.card + (inverseInventory M i U).card + t.card +
        (inverseInventory M i (t.map (Atom.heightResidue M))).card ∧
      (inputInventory T) = s.map (Atom.heightResidue M) ∧
      (outputInventory T M i) = t.map (Atom.heightResidue M) ∧
      (∀ p ∈ T, p.source.height < (M : ℕ) ∧ (p.after i).height < 2 * (M : ℕ)) ∧
      (∀ k : Fin (M : ℕ),
        inventoryCharge M i (phaseHeightRow M (birthInventory T) k) = 0 ∧
        inventoryCharge M i (phaseHeightRow M ((deathInventory T M i)) k) = 0) := by sorry
