-- Prove2me | Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
-- name    : RectangleTilingsStartingCollarFamilyCharge
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:47:45.580243+00:00
-- url     : https://prove2.me/theorems/825d0c05-6db8-5043-b9d4-786b4abfb2eb
-- title:
--   RectangleTilingsStartingCollarFamilyCharge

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
import Definitions.hex_d5.hex_21.Def_RectangleTilingsStartingCollarArrayCharge
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Trimming any collection of starting G inputs keeps the actual cohort charge. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators
open ProjectedArray

theorem finiteRegionCharge_biUnion_disjoint {d : ℕ} {κ : Type*}
    (P : Finset (Box d)) (I : Finset κ) (U : κ → Finset (Site d))
    (hPair : (I : Set κ).PairwiseDisjoint U) :
    finiteRegionCharge P (I.biUnion U) = ∑ i ∈ I, finiteRegionCharge P (U i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (FiniteRegionTiling.empty P).charge_eq_zero
  | @insert i J hi ih =>
    have hJ : (J : Set κ).PairwiseDisjoint U := by
      intro _ ha _ hb hn
      exact hPair (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hn
    have hSplit : Disjoint (U i) (J.biUnion U) := by
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hxj
      have hne : i ≠ j := fun eq => hi (eq.symm ▸ hj)
      exact Finset.disjoint_left.mp (hPair (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) hne) hxi h
    rw [Finset.biUnion_insert, finiteRegionCharge_union _ _ _ hSplit, ih hJ, Finset.sum_insert hi]



/-- One literal cohort may have several starting collars and ordinary
F/G terminals. Replacing the collar inputs preserves its total phase
charge and its existing selected output inventory. -/
theorem StartingColumnCollar.family_trimmed_periodCharge_eq {κ : Type*}
    (M : ℕ+) (I : Finset κ) (U V : κ → Finset (Site 3))
    (hU : (I : Set κ).PairwiseDisjoint U) (hV : (I : Set κ).PairwiseDisjoint V)
    (hRead : ∀ t ∈ I, U t = V t ∨ ∃ C : StartingColumnCollar,
      U t = C.original.gTerminal ∧ V t = C.remainingG ∧
      (∀ k, (M : ℕ) ∣ C.collarWidth k) ∧
      C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1 ∧
      C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    finiteRegionCharge (periodPalette M) (I.biUnion V) = finiteRegionCharge (periodPalette M) (I.biUnion U) := by
  rw [finiteRegionCharge_biUnion_disjoint _ _ _ hV, finiteRegionCharge_biUnion_disjoint _ _ _ hU]
  apply Finset.sum_congr rfl
  intro t ht
  rcases hRead t ht with h | ⟨C, hu, hv, hP, hY, hZ⟩
  · rw [h]
  · rw [hu, hv, C.remainingG_periodCharge_eq M hP hY hZ]



end ContinuousRectangleTilings


