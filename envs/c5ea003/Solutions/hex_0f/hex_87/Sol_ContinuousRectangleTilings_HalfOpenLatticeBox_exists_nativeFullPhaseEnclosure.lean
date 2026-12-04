-- Prove2me | solution 1 for ContinuousRectangleTilings.HalfOpenLatticeBox.exists_nativeFullPhaseEnclosure
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:23:13.839168+00:00
-- url     : https://prove2.me/submissions/f5e4fb92-389b-48ab-b4f3-64162e97c553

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
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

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

/-! The full native enclosure uses the common lateral phase, retains its
normal endpoints and gives each interior face its actual specified pad. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.exists_nativeFullPhaseEnclosure_p2mProof_c283990529fa (A R : HalfOpenLatticeBox 3)
    (phase : Site 3) (mesh pad rim : ℕ) (hMesh : 0 < mesh) (hPad : mesh ≤ pad) (hRim : 2 * mesh ≤ rim)
    (hR : R.IsNestedIn A)
    (hNonspan : ∀ j ≠ (0 : Fin 3), R.lower j ≠ A.lower j ∨ R.upper j ≠ A.upper j)
    (hWalls : ∀ j ≠ (0 : Fin 3),
      (R.lower j = A.lower j ∨ ((pad + mesh + rim : ℕ) : ℤ) ≤ R.lower j - A.lower j) ∧
      (R.upper j = A.upper j ∨ ((pad + mesh + rim : ℕ) : ℤ) ≤ A.upper j - R.upper j)) :
    ∃ E : HalfOpenLatticeBox 3, ∃ outerCorner : Fin 2 → Bool,
      R.IsNestedIn E ∧ E.IsNestedIn A ∧
      E.lower 0 = R.lower 0 ∧ E.upper 0 = R.upper 0 ∧
      (∀ j, R.lower j - E.lower j < ((pad + mesh : ℕ) : ℤ) ∧
        E.upper j - R.upper j < ((pad + mesh : ℕ) : ℤ)) ∧
      (∀ j : Fin 2, let k := Fin.succ j
        (if R.lower k = A.lower k then E.lower k = R.lower k else (pad : ℤ) ≤ R.lower k - E.lower k) ∧
        (if R.upper k = A.upper k then E.upper k = R.upper k else (pad : ℤ) ≤ E.upper k - R.upper k) ∧
        (E.lower k = A.lower k ∨ (rim : ℤ) ≤ E.lower k - A.lower k) ∧
        (E.upper k = A.upper k ∨ (rim : ℤ) ≤ A.upper k - E.upper k) ∧
        E.lower k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (phase k) mesh ∧
        E.upper k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (phase k) mesh ∧
        (if outerCorner j then E.lower k + (pad : ℤ) ≤ R.lower k
          else R.upper k + (pad : ℤ) ≤ E.upper k) ∧
        R.upper k - R.lower k + (pad : ℤ) ≤ E.upper k - E.lower k) := by
  classical
  have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr hMesh
  have hpr : (mesh : ℤ) ≤ pad := Int.ofNat_le.mpr hPad
  have hr : ((2 * mesh : ℕ) : ℤ) ≤ rim := Int.ofNat_le.mpr hRim
  have hRimMesh : (mesh : ℤ) ≤ rim := by push_cast at hr; omega
  have hZero : (0 : ℤ) < ((pad + mesh : ℕ) : ℤ) := by push_cast; omega
  have pick (j : Fin 2) :
      ∃ lo hi : ℤ, let k := j.succ
      A.lower k ≤ lo ∧ lo ≤ R.lower k ∧ R.upper k ≤ hi ∧ hi ≤ A.upper k ∧
      R.lower k - lo < ((pad + mesh : ℕ) : ℤ) ∧ hi - R.upper k < ((pad + mesh : ℕ) : ℤ) ∧
      (if R.lower k = A.lower k then lo = R.lower k else (pad : ℤ) ≤ R.lower k - lo) ∧
      (if R.upper k = A.upper k then hi = R.upper k else (pad : ℤ) ≤ hi - R.upper k) ∧
      (lo = A.lower k ∨ (rim : ℤ) ≤ lo - A.lower k) ∧
      (hi = A.upper k ∨ (rim : ℤ) ≤ A.upper k - hi) ∧
      lo ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (phase k) mesh ∧
      hi ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (phase k) mesh := by
    let k := j.succ
    obtain ⟨l, u, hl, hu, hL, hLmax, hU, hUmax⟩ :=
      exists_phasePadding_endpoints mesh hMesh (phase k) (R.lower k) (R.upper k) pad
    let lo := if R.lower k = A.lower k then R.lower k else l
    let hi := if R.upper k = A.upper k then R.upper k else u
    have hW := hR k
    have hWalls' := hWalls k j.succ_ne_zero
    have hLo :
        A.lower k ≤ lo ∧ lo ≤ R.lower k ∧ R.lower k - lo < ((pad + mesh : ℕ) : ℤ) ∧
        (if R.lower k = A.lower k then lo = R.lower k else (pad : ℤ) ≤ R.lower k - lo) ∧
        (lo = A.lower k ∨ (rim : ℤ) ≤ lo - A.lower k) ∧
        lo ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (phase k) mesh := by
      by_cases he : R.lower k = A.lower k
      · refine ⟨by omega, by simp [lo, he], by simpa [lo, he] using hZero, by simp [lo, he],
          Or.inl (by simp [lo, he]), ?_⟩
        simpa only [lo, if_pos he, he] using (wallTrimmedGridCuts_walls (A.lower k) (A.upper k) (phase k) mesh).1
      · have hw := hWalls'.1.resolve_left he
        have hDist : (rim : ℤ) ≤ l - A.lower k := by push_cast at hw; omega
        simp only [lo, if_neg he]
        refine ⟨by omega, by omega, by push_cast; omega, by omega, Or.inr hDist, ?_⟩
        exact wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hl (hRimMesh.trans hDist) (by omega)
    have hHi :
        R.upper k ≤ hi ∧ hi ≤ A.upper k ∧ hi - R.upper k < ((pad + mesh : ℕ) : ℤ) ∧
        (if R.upper k = A.upper k then hi = R.upper k else (pad : ℤ) ≤ hi - R.upper k) ∧
        (hi = A.upper k ∨ (rim : ℤ) ≤ A.upper k - hi) ∧
        hi ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (phase k) mesh := by
      by_cases he : R.upper k = A.upper k
      · refine ⟨by simp [hi, he], by omega, by simpa [hi, he] using hZero, by simp [hi, he],
          Or.inl (by simp [hi, he]), ?_⟩
        simpa only [hi, if_pos he, he] using (wallTrimmedGridCuts_walls (A.lower k) (A.upper k) (phase k) mesh).2
      · have hw := hWalls'.2.resolve_left he
        have hDist : (rim : ℤ) ≤ A.upper k - u := by push_cast at hw; omega
        simp only [hi, if_neg he]
        refine ⟨by omega, by omega, by push_cast; omega, by omega, Or.inr hDist, ?_⟩
        exact wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hu (by omega) (hRimMesh.trans hDist)
    exact ⟨lo, hi, hLo.1, hLo.2.1, hHi.1, hHi.2.1, hLo.2.2.1, hHi.2.2.1, hLo.2.2.2.1,
      hHi.2.2.2.1, hLo.2.2.2.2.1, hHi.2.2.2.2.1, hLo.2.2.2.2.2, hHi.2.2.2.2.2⟩
  choose lo hi hAL hL hU hAU hGrowL hGrowU hLL hUU hRL hRU hCutL hCutU using pick
  let E : HalfOpenLatticeBox 3 := ⟨Fin.cons (R.lower 0) lo, Fin.cons (R.upper 0) hi⟩
  let C : Fin 2 → Bool := fun j => decide (R.lower j.succ ≠ A.lower j.succ)
  refine ⟨E, C, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · intro j
    exact Fin.cases ⟨le_rfl, (hR 0).2.1, le_rfl⟩ (fun k => ⟨hL k, (hR k.succ).2.1, hU k⟩) j
  · intro j
    exact Fin.cases (hR 0) (fun k => ⟨hAL k, (hL k).trans ((hR k.succ).2.1.trans (hU k)), hAU k⟩) j
  · intro j
    exact Fin.cases (by simpa only [E, Fin.cons_zero, sub_self] using And.intro hZero hZero)
      (fun k => ⟨hGrowL k, hGrowU k⟩) j
  · intro j k
    obtain ⟨hc, hw⟩ : (if C j then lo j + (pad : ℤ) ≤ R.lower k else R.upper k + (pad : ℤ) ≤ hi j) ∧
        R.upper k - R.lower k + (pad : ℤ) ≤ hi j - lo j := by
      have hl := hL j
      have hu := hU j
      by_cases he : R.lower k = A.lower k
      · have hne : R.upper k ≠ A.upper k := (hNonspan k j.succ_ne_zero).resolve_left (not_not_intro he)
        have hg := hUU j
        change (if R.upper k = A.upper k then hi j = R.upper k else _) at hg
        simp only [if_neg hne] at hg
        have hC : C j = false := by simp [C, k, he]
        simp only [hC, Bool.false_eq_true, if_false]
        dsimp only [k] at hg ⊢
        omega
      · have hg := hLL j
        change (if R.lower k = A.lower k then lo j = R.lower k else _) at hg
        simp only [if_neg he] at hg
        have hC : C j = true := by simp [C, k, he]
        simp only [hC, if_true]
        dsimp only [k] at hg ⊢
        omega
    exact ⟨hLL j, hUU j, hRL j, hRU j, hCutL j, hCutU j, hc, hw⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.HalfOpenLatticeBox.exists_nativeFullPhaseEnclosure_p2mProof_c283990529fa := @ContinuousRectangleTilings.HalfOpenLatticeBox.exists_nativeFullPhaseEnclosure_p2mProof_c283990529fa
