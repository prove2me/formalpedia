-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_nearWallRod_axisPadding
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:26:18.099823+00:00
-- url     : https://prove2.me/submissions/8d21c17c-4657-4059-b264-833f03b3d04d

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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Literal phase padding for the normal supports of processor blocks. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_phasePadding_endpoints (M : ℕ) (hM : 0 < M)
    (phase lower upper : ℤ) (gap : ℕ) :
    ∃ a b : ℤ,
      a ≡ phase [ZMOD (M : ℤ)] ∧ b ≡ phase [ZMOD (M : ℤ)] ∧
      lower - (gap : ℤ) - (M : ℤ) < a ∧ a ≤ lower - (gap : ℤ) ∧
      upper + (gap : ℤ) ≤ b ∧ b < upper + (gap : ℤ) + (M : ℤ) := by
  let origin := lower - (gap : ℤ) - (M : ℤ) + 1
  let a := residueLaneStart M origin 0 phase 0
  let b := residueLaneStart M (upper + (gap : ℤ)) 0 phase 0
  have hL := residueLaneStart_spec M hM origin 0 phase 0
  have hR := residueLaneStart_spec M hM (upper + (gap : ℤ)) 0 phase 0
  change origin + (0 : ℤ) * 0 ≤ a ∧ a < origin + (0 : ℤ) * 0 + (M : ℤ) ∧
    a ≡ phase [ZMOD (M : ℤ)] at hL
  change upper + (gap : ℤ) + (0 : ℤ) * 0 ≤ b ∧
    b < upper + (gap : ℤ) + (0 : ℤ) * 0 + (M : ℤ) ∧ b ≡ phase [ZMOD (M : ℤ)] at hR
  dsimp only [origin] at hL
  refine ⟨a, b, hL.2.2, hR.2.2, ?_, ?_, ?_, ?_⟩
  · have := hL.1; omega
  · have := hL.2.1; omega
  · have := hR.1; omega
  · have := hR.2.1; omega











end ContinuousRectangleTilings

end

/-! The actual finite common grid contains the two literal walls and
all fixed-phase lines at distance at least one mesh from them. It is
available before any rib is rounded and also when there are no ribs. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem wallTrimmedGridCuts_walls (lo hi phase : ℤ) (mesh : ℕ) :
    lo ∈ wallTrimmedGridCuts lo hi phase mesh ∧ hi ∈ wallTrimmedGridCuts lo hi phase mesh :=
  ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩







end ContinuousRectangleTilings

end

/-! The rounded rods use the same fixed cut sets as the endpoint-window charts. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem wallTrimmedGridCuts_mem_of_interior (lo hi phase z : ℤ) (mesh : ℕ)
    (hPhase : z ≡ phase [ZMOD (mesh : ℤ)]) (hl : (mesh : ℤ) ≤ z - lo) (hu : (mesh : ℤ) ≤ hi - z) :
    z ∈ wallTrimmedGridCuts lo hi phase mesh := by
  classical
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ?_))
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hPhase⟩



end ContinuousRectangleTilings

/-! A long continuing side may have only fixed early clearance at one
wall. Absorb that endpoint into the literal wall, and round only the
late-far endpoint to the selected grid. Added nonempty slabs keep the
early filling cutoff, and the original raw side is never moved.
-/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_nearWallRod_axisPadding_p2mProof_39a043129aad {d : ℕ} (A R : HalfOpenLatticeBox d)
    (j : Fin d) (phase : ℤ) (mesh cutoff : ℕ) (hMesh : 0 < mesh) (hR : R.IsNestedIn A)
    (hLower : R.lower j = A.lower j ∨ (cutoff : ℤ) ≤ R.lower j - A.lower j)
    (hUpper : R.upper j = A.upper j ∨ (cutoff : ℤ) ≤ A.upper j - R.upper j)
    (hFar : ((cutoff + 3 * mesh : ℕ) : ℤ) ≤ R.lower j - A.lower j ∨
      ((cutoff + 3 * mesh : ℕ) : ℤ) ≤ A.upper j - R.upper j) :
    ∃ lo hi : ℤ, let E := R.axisSlab j lo hi
      R.IsNestedIn E ∧ E.IsNestedIn A ∧
      (lo = R.lower j ∨ (cutoff : ℤ) ≤ R.lower j - lo) ∧
      (hi = R.upper j ∨ (cutoff : ℤ) ≤ hi - R.upper j) ∧
      R.lower j - lo < ((cutoff + 3 * mesh : ℕ) : ℤ) ∧
      hi - R.upper j < ((cutoff + 3 * mesh : ℕ) : ℤ) ∧
      lo ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) phase mesh ∧
      hi ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) phase mesh ∧
      (A.lower j < lo ∨ hi < A.upper j) := by
  obtain ⟨l, u, hl, hu, hL, hLb, hU, hUb⟩ :=
    exists_phasePadding_endpoints mesh hMesh phase (R.lower j) (R.upper j) (cutoff + mesh)
  let budget : ℤ := ((cutoff + 3 * mesh : ℕ) : ℤ)
  let lo := if budget ≤ R.lower j - A.lower j then l else A.lower j
  let hi := if budget ≤ A.upper j - R.upper j then u else A.upper j
  have hm := Int.natCast_pos.mpr hMesh
  have hc := Int.natCast_nonneg cutoff
  have hN := hR j
  have hLo : A.lower j ≤ lo ∧ lo ≤ R.lower j ∧
      (lo = R.lower j ∨ (cutoff : ℤ) ≤ R.lower j - lo) ∧
      R.lower j - lo < budget ∧
      lo ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) phase mesh := by
    by_cases hFarL : budget ≤ R.lower j - A.lower j
    · simp only [lo, if_pos hFarL]
      dsimp only [budget] at hFarL ⊢
      push_cast at hFarL hL hLb ⊢
      refine ⟨by omega, by omega, Or.inr (by omega), by omega, ?_⟩
      apply wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hl <;> omega
    · simp only [lo, if_neg hFarL]
      refine ⟨le_rfl, hN.1, ?_, by dsimp only [budget] at *; omega,
        (wallTrimmedGridCuts_walls _ _ _ _).1⟩
      exact hLower.imp (fun he => he.symm) id
  have hHi : R.upper j ≤ hi ∧ hi ≤ A.upper j ∧
      (hi = R.upper j ∨ (cutoff : ℤ) ≤ hi - R.upper j) ∧
      hi - R.upper j < budget ∧
      hi ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) phase mesh := by
    by_cases hFarU : budget ≤ A.upper j - R.upper j
    · simp only [hi, if_pos hFarU]
      dsimp only [budget] at hFarU ⊢
      push_cast at hFarU hU hUb ⊢
      refine ⟨by omega, by omega, Or.inr (by omega), by omega, ?_⟩
      apply wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hu <;> omega
    · simp only [hi, if_neg hFarU]
      refine ⟨hN.2.2, le_rfl, hUpper.imp (fun he => he.symm) id, by dsimp only [budget] at *; omega,
        (wallTrimmedGridCuts_walls _ _ _ _).2⟩
  have hNonspan : A.lower j < lo ∨ hi < A.upper j := by
    rcases hFar with hFar | hFar
    · have hFar' : budget ≤ R.lower j - A.lower j := hFar
      rw [show lo = l from if_pos hFar']
      dsimp only [budget] at hFar'
      push_cast at hFar' hLb
      exact Or.inl (by omega)
    · have hFar' : budget ≤ A.upper j - R.upper j := hFar
      rw [show hi = u from if_pos hFar']
      dsimp only [budget] at hFar'
      push_cast at hFar' hUb
      exact Or.inr (by omega)
  refine ⟨lo, hi, ?_, ?_, hLo.2.2.1, hHi.2.2.1, hLo.2.2.2.1, hHi.2.2.2.1,
    hLo.2.2.2.2, hHi.2.2.2.2, hNonspan⟩
  · intro k
    by_cases h : k = j
    · subst k
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLo.2.1 (And.intro hN.2.1 hHi.1)
    · simp only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne h, le_refl, true_and, and_true]
      exact (hR k).2.1
  · intro k
    by_cases h : k = j
    · subst k
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLo.1 (And.intro (hLo.2.1.trans (hN.2.1.trans hHi.1)) hHi.2.1)
    · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne h] using hR k

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_nearWallRod_axisPadding_p2mProof_39a043129aad := @ContinuousRectangleTilings.exists_nearWallRod_axisPadding_p2mProof_39a043129aad
