-- Prove2me | solution 1 for ContinuousRectangleTilings.OpenCornerExteriorMode.nativeObstacle_eq_terminals_union_arms
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:42:19.697578+00:00
-- url     : https://prove2.me/submissions/2a9bb743-1c1b-4f06-9690-370f6163e29c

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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_62.hex_c0.Def_RectangleTilingsNetworkOpenCornerExterior
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Exceptional local exterior charts with zero, one or two actual native exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings



namespace OpenCornerExteriorMode





private theorem empty_hull_cells (a : Site 3) (s : Fin 3 → Bool) :
    (openCornerHull a s 0).finsetCells = ∅ := by
  ext u
  simp only [openCornerHull, mem_openCornerBox, Finset.notMem_empty, iff_false]
  intro h
  have h0 := h 0
  simp at h0
  omega

theorem nativeObstacle_parked (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    parked.nativeObstacle a s f L = (openCornerArenas a s f L).footprint.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

theorem nativeObstacle_ending (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    ending.nativeObstacle a s f L = (openCornerArenas a s f L).fArena.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

private theorem nativeObstacle_starting_eq_carrier_arm (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    startingParked.nativeObstacle a s f L = (openCornerArenas a s f L).carrier.finsetCells ∪
      (openCornerArenas a s f L).gArm.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

theorem nativeObstacle_startingParked (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) :
    startingParked.nativeObstacle a s f L = (openCornerArenas a s f L).footprint.finsetCells ∪
      (openCornerArenas a s f L).gArena := by
  let A := openCornerArenas a s f L
  have h := openCornerArenas_partitions a s f L hL
  have he : startingParked.nativeObstacle a s f L = A.carrier.finsetCells ∪ A.gArm.finsetCells :=
    nativeObstacle_starting_eq_carrier_arm a s f L
  rw [he, ← h.gArena_split, h.gTerminal_eq]
  ext u
  have hF : u ∈ A.footprint.finsetCells → u ∈ A.carrier.finsetCells := fun hu => h.footprint_inCarrier hu
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem nativeObstacle_both (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    (startAndEnd.nativeObstacle a s f L : Set (Site 3)) = openCornerNode a s f L := by
  ext u
  simp [nativeObstacle, obstacleBoxes, openCornerNode, OpenCornerArenas.gArena, Fin.exists_fin_succ]

















end OpenCornerExteriorMode

















































end ContinuousRectangleTilings

end

/-! The actual periodic core inside each native F or G arm. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings



theorem nativeExitArm_zero (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    nativeExitArm a s f L 0 = (openCornerArenas a s f L).fArm := by
  apply HalfOpenLatticeBox.ext
  all_goals
    funext j
    fin_cases j <;> simp [nativeExitArm, openCornerArenas, openCornerRect, openCornerReach, openCornerBox]

theorem nativeExitArm_one (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    nativeExitArm a s f L 1 = (openCornerArenas a s f L).gArm := by
  apply HalfOpenLatticeBox.ext
  all_goals
    funext j
    fin_cases j <;> simp [nativeExitArm, openCornerArenas, openCornerRect, openCornerReach, openCornerBox]











end ContinuousRectangleTilings

end

/-! Literal terminals and returned sleeves in the native F/G arena. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

open OpenCornerExteriorMode



theorem OpenCornerExteriorMode.nativeObstacle_eq_terminals_union_arms_p2mProof_33916523bed3
    {I : Type} [Fintype I] (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j)
    (axis : I → Fin 3) (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    mode.nativeObstacle a s f L = mode.nativeTerminals a s f L ∪
      Finset.univ.biUnion (fun t => (nativeExitArm a s f L (axis t)).finsetCells) := by
  classical
  let A := openCornerArenas a s f L
  have part := openCornerArenas_partitions a s f L hL
  have hArms :
      Finset.univ.biUnion (fun t => (nativeExitArm a s f L (axis t)).finsetCells) =
        (if mode.hasExit 0 then A.fArm.finsetCells else ∅) ∪
        (if mode.hasExit 1 then A.gArm.finsetCells else ∅) := by
    ext x
    constructor
    · intro hx
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
      have he := (hTag (axis t)).mpr ⟨t, rfl⟩
      have hKind (j : Fin 3) (hj : j ≠ 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
      have hc := hKind (axis t) (OpenCornerExteriorMode.hasExit_ne_vertical he)
      rcases hc with h | h
      · rw [h, nativeExitArm_zero] at ht
        have hm : mode.hasExit 0 := h ▸ he
        exact Finset.mem_union_left _ (by simpa only [if_pos hm] using ht)
      · rw [h, nativeExitArm_one] at ht
        have hm : mode.hasExit 1 := h ▸ he
        exact Finset.mem_union_right _ (by simpa only [if_pos hm] using ht)
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · by_cases hm : mode.hasExit 0
        · obtain ⟨t, ht⟩ := (hTag 0).mp hm
          refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ?_⟩
          rw [ht, nativeExitArm_zero]
          simpa only [if_pos hm] using hx
        · simp [hm] at hx
      · by_cases hm : mode.hasExit 1
        · obtain ⟨t, ht⟩ := (hTag 1).mp hm
          refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ?_⟩
          rw [ht, nativeExitArm_one]
          simpa only [if_pos hm] using hx
        · simp [hm] at hx
  rw [hArms]
  cases mode
  · rw [nativeObstacle_parked]
    simp [nativeTerminals, hasExit]
  · rw [nativeObstacle_ending, ← part.fArena_split]
    simp [nativeTerminals, hasExit, A]
  · rw [nativeObstacle_startingParked a s f L hL, ← part.gArena_split]
    simp [nativeTerminals, hasExit, A, Finset.union_assoc]
  · ext x
    have he : x ∈ OpenCornerExteriorMode.startAndEnd.nativeObstacle a s f L ↔
        x ∈ A.fArena.finsetCells ∪ A.gArena := by
      change x ∈ ((OpenCornerExteriorMode.startAndEnd.nativeObstacle a s f L : Set (Site 3))) ↔ _
      rw [nativeObstacle_both]
      rfl
    rw [he, ← part.fArena_split, ← part.gArena_split]
    have hF : OpenCornerExteriorMode.startAndEnd.hasExit 0 := Or.inl rfl
    have hG : OpenCornerExteriorMode.startAndEnd.hasExit 1 := Or.inr rfl
    simp only [nativeTerminals, if_pos hF, if_pos hG, Finset.mem_union]
    change (x ∈ A.footprint.finsetCells ∨ x ∈ A.fArm.finsetCells) ∨ (x ∈ A.gTerminal ∨ x ∈ A.gArm.finsetCells) ↔
      (x ∈ A.footprint.finsetCells ∨ x ∈ A.gTerminal) ∨ (x ∈ A.fArm.finsetCells ∨ x ∈ A.gArm.finsetCells)
    constructor
    · rintro ((h | h) | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.OpenCornerExteriorMode.nativeObstacle_eq_terminals_union_arms_p2mProof_33916523bed3 := @ContinuousRectangleTilings.OpenCornerExteriorMode.nativeObstacle_eq_terminals_union_arms_p2mProof_33916523bed3
