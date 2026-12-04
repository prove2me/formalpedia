-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.ArrayTrack.exists_of_parallelBalance
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:09:37.975481+00:00
-- url     : https://prove2.me/submissions/e72c3b05-dd42-4f89-87b1-d59809982175

import Mathlib.Tactic.Abel
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Init
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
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
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Definitions.hex_14.hex_15.Def_RectangleTilingsArrayHeightGroups
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_de.hex_42.Def_RectangleTilingsArrayInventory
import Definitions.hex_6b.hex_05.Def_RectangleTilingsParallelArrayPlan
import Definitions.hex_a5.hex_35.Def_RectangleTilingsParallelArrayTracks
import Definitions.hex_f0.hex_52.Def_RectangleTilingsParallelArrayUpdates
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_1b.hex_38.Def_RectangleTilingsPositiveInventory
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-!
# Positive projected-tile arrays over the period base

The coefficient ring kills only the three period rods. Array atoms retain
their original tile type, integer transverse anchor, and literal natural
height. A translated row gives an entirely positive inverse, and an original
normal-side height increment gives its exact polynomial ideal relation.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators







































theorem atomCharge_row_sum_eq_zero {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) (j : Fin 3) (hdiv : (deleteAxisBox i a.tile.val j : ℕ) ∣ (M : ℕ)) :
    (∑ k ∈ Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ)),
      atomCharge M i (rowAtom i a j k)) = 0 := by
  change (∑ k ∈ Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ)),
    Polynomial.C (footprintCharge M i (rowAtom i a j k)) * geometricFactor Polynomial.X a.height) = 0
  rw [← Finset.sum_mul, ← map_sum, footprintCharge_row_sum_eq_zero M i a j hdiv, map_zero, zero_mul]

/-- Removing the original zero-phase atom leaves a positive row inverse
with exactly the same original type and literal height. -/
theorem atomCharge_row_erase_sum {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (a : Atom P) (j : Fin 3) (hdiv : (deleteAxisBox i a.tile.val j : ℕ) ∣ (M : ℕ)) :
    (∑ k ∈ (Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ))).erase 0,
      atomCharge M i (rowAtom i a j k)) = -atomCharge M i a := by
  have hn : 0 < (deleteAxisBox i a.tile.val j : ℕ) := (deleteAxisBox i a.tile.val j).pos
  have hcount : 0 < (M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ) :=
    Nat.div_pos (Nat.le_of_dvd M.pos hdiv) hn
  have hs := Finset.sum_erase_add
    (Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ)))
    (fun k => atomCharge M i (rowAtom i a j k)) (Finset.mem_range.mpr hcount)
  dsimp only at hs
  rw [rowAtom_zero, atomCharge_row_sum_eq_zero M i a j hdiv] at hs
  exact eq_neg_of_add_eq_zero_left hs



















end ContinuousRectangleTilings.ProjectedArray

end

/-!
# Positive sequences of original array updates

Use the tile-spaced phase row to reverse each individual height update.
A zero polynomial inventory is neutral separately at every positive
height, as seen by consecutive coefficient differences.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}









theorem inventoryCharge_inverseRow (M : ℕ+) (i : Fin 4) (a : Atom P) (j : Fin 3)
    (hdiv : (deleteAxisBox i a.tile.val j : ℕ) ∣ (M : ℕ)) :
    inventoryCharge M i (inverseRow M i a j) = -atomCharge M i a := by
  unfold inventoryCharge inverseRow
  change (((Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ))).erase 0).val.map
    (rowAtom i a j) |>.map (atomCharge M i)).sum = _
  rw [Multiset.map_map]
  exact atomCharge_row_erase_sum M i a j hdiv











private theorem coeff_geometricFactor_X {A : Type*} [CommRing A] (n k : ℕ) :
    (geometricFactor (Polynomial.X : Polynomial A) n).coeff k = if k < n then 1 else 0 := by
  unfold geometricFactor
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem atomCharge_coeff (M : ℕ+) (i : Fin 4) (a : Atom P) (k : ℕ) :
    (atomCharge M i a).coeff k = if k < a.height then footprintCharge M i a else 0 := by
  unfold atomCharge
  rw [Polynomial.coeff_C_mul, coeff_geometricFactor_X]
  by_cases hk : k < a.height <;> simp [hk]



/-- The footprint charge at one literal positive height is recovered by
taking two consecutive coefficients of the inventory polynomial. -/
theorem inventoryCharge_heightRow (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P)) (k : ℕ) :
    ((s.filter (fun a => a.height = k + 1)).map (footprintCharge M i)).sum =
      (inventoryCharge M i s).coeff k - (inventoryCharge M i s).coeff (k + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hone :
        (if a.height = k + 1 then footprintCharge M i a else 0) =
        (atomCharge M i a).coeff k - (atomCharge M i a).coeff (k + 1) := by
      rw [atomCharge_coeff, atomCharge_coeff]
      by_cases ha : a.height = k + 1
      · simp [ha]
      · by_cases hk : k + 1 < a.height
        · simp [ha, hk, (Nat.lt_succ_self k).trans hk]
        · have hk' : ¬ k < a.height := by omega
          simp [ha, hk, hk']
    have hcons (j : ℕ) :
        (inventoryCharge M i (a ::ₘ s)).coeff j =
          (atomCharge M i a).coeff j + (inventoryCharge M i s).coeff j := by
      rw [← Multiset.singleton_add, map_add, Polynomial.coeff_add]
      simp only [inventoryCharge, multisetInventoryCharge_singleton]
    rw [hcons, hcons]
    by_cases ha : a.height = k + 1
    · rw [Multiset.filter_cons_of_pos s ha, Multiset.map_cons, Multiset.sum_cons, ih]
      rw [if_pos ha] at hone
      rw [hone]
      abel
    · rw [Multiset.filter_cons_of_neg s ha, ih]
      simp only [if_neg ha] at hone
      rw [sub_eq_zero.mp hone.symm]
      abel

theorem neutral_inventory_heightRow (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P))
    (hs : inventoryCharge M i s = 0) (k : ℕ) :
    ((s.filter (fun a => a.height = k + 1)).map (footprintCharge M i)).sum = 0 := by
  rw [inventoryCharge_heightRow, hs]
  simp

end ContinuousRectangleTilings.ProjectedArray

end

/-!
# Fixed-height positive array operations

Each neutral polynomial inventory splits into neutral rows of a single
literal height. This refines the algebraic path to precisely the kinds
of neutral regions used by the geometric array movie.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}





theorem inventoryCharge_at_literal_height (M : ℕ+) (i : Fin 4) (row : Multiset (Atom P)) (k : ℕ)
    (hk : ∀ a ∈ row, a.height = k) :
    inventoryCharge M i row =
      Polynomial.C ((row.map (footprintCharge M i)).sum) * geometricFactor Polynomial.X k := by
  induction row using Multiset.induction_on with
  | empty => simp
  | cons a row ih =>
    have ha : a.height = k := hk a (Multiset.mem_cons_self _ _)
    have ht : ∀ b ∈ row, b.height = k := fun b hb => hk b (Multiset.mem_cons_of_mem hb)
    rw [← Multiset.singleton_add, map_add]
    rw [ih ht]
    simp only [inventoryCharge, multisetInventoryCharge_singleton, Multiset.map_add,
      Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton, map_add, add_mul, atomCharge, ha]

theorem neutral_filter_height (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P)) (k : ℕ)
    (hs : inventoryCharge M i s = 0) :
    inventoryCharge M i (s.filter fun a => a.height = k) = 0 := by
  rw [inventoryCharge_at_literal_height M i _ k (fun a ha => (Multiset.mem_filter.mp ha).2)]
  cases k with
  | zero => simp [geometricFactor]
  | succ k =>
    rw [neutral_inventory_heightRow M i s hs k]
    simp




end ContinuousRectangleTilings.ProjectedArray

end

/-! A bounded-depth positive word with two lists of neutral height rows. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}



theorem inverseInventory_charge (M : ℕ+) (i : Fin 4) (U : Multiset (Atom P))
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    inventoryCharge M i (inverseInventory M i U) = -inventoryCharge M i U := by
  induction U using Multiset.induction_on with
  | empty => simp [inverseInventory]
  | cons a U ih =>
    rw [inverseInventory, Multiset.cons_bind, map_add, ← inverseInventory, ih,
      inventoryCharge_inverseRow M i a 0 (hM a.tile.val a.tile.property (i.succAbove 0))]
    rw [← Multiset.singleton_add, map_add]
    rw [show inventoryCharge M i ({a} : Multiset (Atom P)) = atomCharge M i a from by simp [inventoryCharge]]
    abel

theorem inverseInventory_height_bound (M : ℕ+) (i : Fin 4) (U : Multiset (Atom P))
    (hU : ∀ a ∈ U, a.height < (M : ℕ)) :
    ∀ b ∈ inverseInventory M i U, b.height < (M : ℕ) := by
  intro b hb
  obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.mp hb
  unfold inverseRow at hb
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hb
  exact hU a ha







end ContinuousRectangleTilings.ProjectedArray

end

/-! The parallel array word uses one index per persistent physical track. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}





namespace ArrayTrack















private theorem rowHeightResidue_eq (M : ℕ+) (A : Multiset (Atom P))
    (hA : ∀ a ∈ A, a.height < (M : ℕ)) : A.map (Atom.heightResidue M) = A := by
  nth_rw 2 [← Multiset.map_id A]
  apply Multiset.map_congr rfl
  intro p hp
  apply Atom.ext
  · rfl
  · rfl
  · exact Nat.mod_eq_of_lt (hA p hp)

private theorem residuedHeight_lt (M : ℕ+) (A : Multiset (Atom P)) (a : Atom P)
    (ha : a ∈ A.map (Atom.heightResidue M)) : a.height < (M : ℕ) := by
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp ha
  exact Nat.mod_lt _ M.pos

/-- A track is indexed once and occupies its assigned birth row and
death column. A track changes height through one original-tile update. -/
theorem exists_of_parallelBalance_p2mProof_a98181069841 {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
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
        inventoryCharge M i (phaseHeightRow M ((deathInventory T M i)) k) = 0) := by
  let S := s.map (Atom.heightResidue M)
  let E := t.map (Atom.heightResidue M)
  let V := U.map (fun a => (heightUpdate i a).heightResidue M)
  let A := inverseInventory M i U
  let B := inverseInventory M i E
  let T :=
    S.map (ArrayTrack.mk .input) + U.map (ArrayTrack.mk .update) + A.map (ArrayTrack.mk .auxiliary) +
    E.map (ArrayTrack.mk .output) + B.map (ArrayTrack.mk .auxiliary)
  have hS := residuedHeight_lt M s
  have hE := residuedHeight_lt M t
  have hA := inverseInventory_height_bound M i U hU
  have hB := inverseInventory_height_bound M i E hE
  have idS := rowHeightResidue_eq M S hS
  have idE := rowHeightResidue_eq M E hE
  have idA := rowHeightResidue_eq M A hA
  have idB := rowHeightResidue_eq M B hB
  have hStart : (inputInventory T) = S := by
    simp [inputInventory, T, Multiset.filter_add, Multiset.filter_map, Function.comp_def, Multiset.map_map]
  have hEnd : (outputInventory T M i) = E := by
    simp [outputInventory, T, Multiset.filter_add, Multiset.filter_map, Function.comp_def,
      Multiset.map_map, after, idE]
  have hBirth : (birthInventory T) = U + A + E + B := by
    simp [birthInventory, T, Multiset.filter_add, Multiset.filter_map, Function.comp_def, Multiset.map_map]
  have hDeath : (deathInventory T M i) = S + V + A + B := by
    simp [deathInventory, T, Multiset.filter_add, Multiset.filter_map, Function.comp_def,
      Multiset.map_map, after, V, idS, idA, idB]
  have hCA : inventoryCharge M i A = -inventoryCharge M i U := inverseInventory_charge M i U hM
  have hCB : inventoryCharge M i B = -inventoryCharge M i E := inverseInventory_charge M i E hM
  have hb : inventoryCharge M i (birthInventory T) = 0 := by
    rw [hBirth]
    simp only [map_add, hCA, hCB]
    abel
  have hd : inventoryCharge M i ((deathInventory T M i)) = 0 := by
    change inventoryCharge M i S + inventoryCharge M i V =
      inventoryCharge M i E + inventoryCharge M i U at hBalance
    simp only [hDeath, map_add, hBalance, hCA, hCB]
    abel
  have hCount : T.card = s.card + U.card + A.card + t.card + B.card := by
    simp [T, S, E, Multiset.card_add]
  refine ⟨T, hCount, hStart, hEnd, ?_, fun k => ⟨neutral_filter_height M i _ k.val hb, neutral_filter_height M i _ k.val hd⟩⟩
  intro p hp
  have hStay (kind : ArrayTrackKind) (hn : kind ≠ .update) (a : Atom P) (ha : a.height < (M : ℕ)) :
      ((ArrayTrack.mk kind a).source).height < (M : ℕ) ∧
        ((ArrayTrack.mk kind a).after i).height < 2 * (M : ℕ) := by
    simp only [after, if_neg hn]
    exact ⟨ha, by omega⟩
  simp only [T, Multiset.mem_add, Multiset.mem_map] at hp
  rcases hp with (((⟨a, haa, rfl⟩ | ⟨a, haa, rfl⟩) | ⟨a, haa, rfl⟩) | ⟨a, haa, rfl⟩) | ⟨a, haa, rfl⟩
  · exact hStay .input (by decide) a (hS a haa)
  · have h := hU a haa
    have hs := Nat.le_of_dvd M.pos (hM a.tile.val a.tile.property i)
    refine ⟨h, ?_⟩
    change a.height + (a.tile.val i : ℕ) < 2 * (M : ℕ)
    omega
  · exact hStay .auxiliary (by decide) a (hA a haa)
  · exact hStay .output (by decide) a (hE a haa)
  · exact hStay .auxiliary (by decide) a (hB a haa)



end ArrayTrack
end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.ArrayTrack.exists_of_parallelBalance_p2mProof_a98181069841 := @ContinuousRectangleTilings.ProjectedArray.ArrayTrack.exists_of_parallelBalance_p2mProof_a98181069841
