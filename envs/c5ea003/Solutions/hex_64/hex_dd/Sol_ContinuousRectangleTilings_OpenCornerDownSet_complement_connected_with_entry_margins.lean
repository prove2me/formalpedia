-- Prove2me | solution 1 for ContinuousRectangleTilings.OpenCornerDownSet.complement_connected_with_entry_margins
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:58:34.117225+00:00
-- url     : https://prove2.me/submissions/802f8e66-b8a8-44cb-8561-ea0f6cb2987e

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_62.hex_c0.Def_RectangleTilingsNetworkOpenCornerExterior
import Definitions.hex_06.hex_d3.Def_RectangleTilingsLocalCohortExterior
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours

/-!
# The exterior at an open-corner physical node

The union of its actual F and G arenas is downward closed in the
oriented positive orthant. Every exterior point can move to the common
far corner within the upward orthant starting at that point.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

private theorem cells_openCornerBox (anchor : Site 3) (reverse : Fin 3 → Bool) (lo hi u : Site 3) :
    u ∈ (openCornerBox anchor reverse lo hi).cells ↔
      ∀ j, lo j ≤ openCornerCoordinate anchor reverse u j ∧ openCornerCoordinate anchor reverse u j < hi j :=
  ((openCornerBox anchor reverse lo hi).mem_finsetCells_iff u).symm.trans
    (mem_openCornerBox anchor reverse lo hi u)



theorem OpenCornerDownSet.complement_connected (anchor : Site 3) (reverse : Fin 3 → Bool)
    (hi : Site 3) {obstacle : Set (Site 3)} (h : OpenCornerDownSet anchor reverse obstacle) :
    RegionPathConnected WireGridAdjacent ((openCornerBox anchor reverse 0 hi).cells \ obstacle) := by
  let f : Site 3 := fun j => if reverse j then anchor j - hi j else anchor j + (hi j - 1)
  have hf (j : Fin 3) : openCornerCoordinate anchor reverse f j = hi j - 1 := by
    cases hr : reverse j <;> simp [openCornerCoordinate, f, hr]
  let exterior := (openCornerBox anchor reverse 0 hi).cells \ obstacle
  have hp (p : Site 3) (hp : p ∈ exterior) : RegionPath WireGridAdjacent exterior p f := by
    let lo := openCornerCoordinate anchor reverse p
    let upperOrthant := openCornerBox anchor reverse lo hi
    have hb := (cells_openCornerBox anchor reverse 0 hi p).mp hp.1
    have hsub : upperOrthant.cells ⊆ exterior := by
      intro u hu
      have hs := (cells_openCornerBox anchor reverse lo hi u).mp hu
      refine ⟨(cells_openCornerBox anchor reverse 0 hi u).mpr ?_, ?_⟩
      · intro j
        exact ⟨(hb j).1.trans (hs j).1, (hs j).2⟩
      · intro ho
        exact hp.2 (h ho (fun j => (hb j).1) (fun j => (hs j).1))
    have hpu : p ∈ upperOrthant.cells :=
      (cells_openCornerBox anchor reverse lo hi p).mpr (fun j => ⟨le_rfl, (hb j).2⟩)
    have hfu : f ∈ upperOrthant.cells := by
      apply (cells_openCornerBox anchor reverse lo hi f).mpr
      intro j
      rw [hf]
      exact ⟨by have hJ := (hb j).2; exact Int.le_sub_one_of_lt hJ, by omega⟩
    exact regionPath_mono (upperOrthant.facePathConnected hpu hfu) hsub
  intro p q h₁ h₂
  exact (hp p h₁).trans
    (Relation.ReflTransGen.symmetric (fun _ _ he => ⟨he.2.1, he.1, he.2.2.symm⟩) (hp q h₂))









end ContinuousRectangleTilings

end

/-! Local fat exterior chart at an exceptional open-corner physical node. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

private theorem cells_openCorner (anchor : Site 3) (reverse : Fin 3 → Bool) (lo hi u : Site 3) :
    u ∈ (openCornerBox anchor reverse lo hi).cells ↔
      ∀ j, lo j ≤ openCornerCoordinate anchor reverse u j ∧ openCornerCoordinate anchor reverse u j < hi j :=
  ((openCornerBox anchor reverse lo hi).mem_finsetCells_iff u).symm.trans (mem_openCornerBox anchor reverse lo hi u)



private theorem openCornerFar_coord (anchor : Site 3) (reverse : Fin 3 → Bool) (hi : Site 3) (j : Fin 3) :
    openCornerCoordinate anchor reverse (openCornerFar anchor reverse hi) j = hi j - 1 := by
  cases h : reverse j <;> simp [openCornerFar, openCornerCoordinate, h]

/-- Negative extensions remain available for detours. This covers an
interior neighborhood and a neighborhood clipped at any subset of its
three entry faces, for any independent orientations. -/
theorem OpenCornerDownSet.complement_connected_with_entry_margins_p2mProof_282c785e3724
    (anchor : Site 3) (reverse : Fin 3 → Bool) (lo hi : Site 3)
    {obstacle : Set (Site 3)}
    (hDown : OpenCornerDownSet anchor reverse obstacle)
    (hLo : ∀ j, lo j ≤ 0) (hHi : ∀ j, 0 < hi j)
    (hBound : ∀ u ∈ obstacle, ∀ j, 0 ≤ openCornerCoordinate anchor reverse u j ∧
      openCornerCoordinate anchor reverse u j < hi j - 1) :
    RegionPathConnected WireGridAdjacent ((openCornerBox anchor reverse lo hi).cells \ obstacle) := by
  classical
  let f := openCornerFar anchor reverse hi
  let exterior := (openCornerBox anchor reverse lo hi).cells \ obstacle
  have hFar (j : Fin 3) : openCornerCoordinate anchor reverse f j = hi j - 1 := openCornerFar_coord _ _ _ _
  have hF : f ∈ exterior := by
    refine ⟨(cells_openCorner _ _ _ _ _).mpr (fun j => ?_), fun h => ?_⟩
    · rw [hFar]
      have hl := hLo j
      have hh := hHi j
      omega
    · have hb := (hBound f h 0).2
      rw [hFar] at hb
      exact (lt_irrefl _ hb)
  have path (u : Site 3) (hu : u ∈ exterior) : RegionPath WireGridAdjacent exterior u f := by
    have huv := (cells_openCorner _ _ _ _ _).mp hu.1
    by_cases hPos : ∀ j, 0 ≤ openCornerCoordinate anchor reverse u j
    · have hSub : (openCornerBox anchor reverse 0 hi).cells \ obstacle ⊆ exterior := by
        intro v hv
        have h := (cells_openCorner _ _ _ _ _).mp hv.1
        exact ⟨(cells_openCorner _ _ _ _ _).mpr (fun j => ⟨(hLo j).trans (h j).1, (h j).2⟩), hv.2⟩
      have hU : u ∈ (openCornerBox anchor reverse 0 hi).cells \ obstacle :=
        ⟨(cells_openCorner _ _ _ _ _).mpr (fun j => ⟨hPos j, (huv j).2⟩), hu.2⟩
      have hFarPos : f ∈ (openCornerBox anchor reverse 0 hi).cells \ obstacle := by
        refine ⟨(cells_openCorner _ _ _ _ _).mpr (fun j => ?_), hF.2⟩
        rw [hFar]
        have hh := hHi j
        exact ⟨by change (0 : ℤ) ≤ hi j - 1; omega, by omega⟩
      exact regionPath_mono ((hDown.complement_connected anchor reverse hi) hU hFarPos) hSub
    · push_neg at hPos
      obtain ⟨j, hj⟩ := hPos
      let k : Fin 3 := if j = 0 then 1 else 0
      have hkj : k ≠ j := by dsimp [k]; split <;> grind
      let v : Site 3 := Function.update u k (f k)
      have hVeq (t : Fin 3) (h : t ≠ k) :
          openCornerCoordinate anchor reverse v t = openCornerCoordinate anchor reverse u t := by
        simp [openCornerCoordinate, v, Function.update_of_ne h]
      have hVk : openCornerCoordinate anchor reverse v k = hi k - 1 := by
        have h : v k = f k := Function.update_self k (f k) u
        simpa only [openCornerCoordinate, h] using hFar k
      let old := openCornerBox anchor reverse lo (Function.update hi j 0)
      let new := openCornerBox anchor reverse (Function.update lo k (hi k - 1)) hi
      have hOld (p : Site 3) (hp : p ∈ old.cells) : p ∈ exterior := by
        have hr := (cells_openCorner _ _ _ _ _).mp hp
        refine ⟨(cells_openCorner _ _ _ _ _).mpr (fun t => ⟨(hr t).1, ?_⟩), fun h => ?_⟩
        · by_cases ht : t = j
          · subst t
            have h := (hr j).2
            rw [Function.update_self] at h
            exact h.trans (hHi j)
          · simpa only [Function.update_of_ne ht] using (hr t).2
        · have hneg := (hr j).2
          rw [Function.update_self] at hneg
          exact (not_lt_of_ge (hBound p h j).1) hneg
      have hNew (p : Site 3) (hp : p ∈ new.cells) : p ∈ exterior := by
        have hr := (cells_openCorner _ _ _ _ _).mp hp
        refine ⟨(cells_openCorner _ _ _ _ _).mpr (fun t => ⟨?_, (hr t).2⟩), fun h => ?_⟩
        · by_cases ht : t = k
          · subst t
            have h := (hr k).1
            rw [Function.update_self] at h
            have hh := hHi k
            have hl := hLo k
            omega
          · simpa only [Function.update_of_ne ht] using (hr t).1
        · have hlow := (hr k).1
          rw [Function.update_self] at hlow
          exact (not_lt_of_ge hlow) (hBound p h k).2
      have hOldU : u ∈ old.cells := (cells_openCorner _ _ _ _ _).mpr (fun t => by
        refine ⟨(huv t).1, ?_⟩
        by_cases h : t = j
        · subst t
          simpa only [Function.update_self] using hj
        · simpa only [Function.update_of_ne h] using (huv t).2)
      have hV (t : Fin 3) : lo t ≤ openCornerCoordinate anchor reverse v t ∧
          openCornerCoordinate anchor reverse v t < hi t := by
        by_cases h : t = k
        · subst t
          rw [hVk]
          have hh := hHi k
          have hl := hLo k
          omega
        · rw [hVeq t h]
          exact huv t
      have hOldV : v ∈ old.cells := (cells_openCorner _ _ _ _ _).mpr (fun t => by
        refine ⟨(hV t).1, ?_⟩
        by_cases h : t = j
        · subst t
          rw [Function.update_self, hVeq j (Ne.symm hkj)]
          exact hj
        · rw [Function.update_of_ne h]
          exact (hV t).2)
      have hNewV : v ∈ new.cells := (cells_openCorner _ _ _ _ _).mpr (fun t => by
        refine ⟨?_, (hV t).2⟩
        by_cases h : t = k
        · subst t
          rw [Function.update_self, hVk]
        · rw [Function.update_of_ne h]
          exact (hV t).1)
      have hNewF : f ∈ new.cells := (cells_openCorner _ _ _ _ _).mpr (fun t => by
        refine ⟨?_, ((cells_openCorner _ _ _ _ _).mp hF.1 t).2⟩
        by_cases h : t = k
        · subst t
          rw [Function.update_self, hFar]
        · rw [Function.update_of_ne h]
          exact ((cells_openCorner _ _ _ _ _).mp hF.1 t).1)
      exact (regionPath_mono (old.facePathConnected hOldU hOldV) hOld).trans
        (regionPath_mono (new.facePathConnected hNewV hNewF) hNew)
  intro u v hu hv
  exact (path u hu).trans
    (Relation.ReflTransGen.symmetric (fun _ _ he => ⟨he.2.1, he.1, he.2.2.symm⟩) (path v hv))









end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.OpenCornerDownSet.complement_connected_with_entry_margins_p2mProof_282c785e3724 := @ContinuousRectangleTilings.OpenCornerDownSet.complement_connected_with_entry_margins_p2mProof_282c785e3724
