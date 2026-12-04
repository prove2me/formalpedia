-- Prove2me | Definitions.hex_b0.hex_17.Def_RectangleTilingsLateHelperCapFaceExports
-- name    : RectangleTilingsLateHelperCapFaceExports
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:55:59.630803+00:00
-- url     : https://prove2.me/theorems/b017b5c6-b662-50c8-a0b9-d1fdd63a6a71
-- title:
--   RectangleTilingsLateHelperCapFaceExports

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
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_12.hex_1f.Def_RectangleTilingsRosteredPositiveCapCore
import Definitions.hex_27.hex_53.Def_RectangleTilingsCapFaceSourceSeparation
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Place the outlets of one literal cap collar with a late-wide helper
coordinate and a fixed-width physical transverse coordinate. The time
height and the required original physical width precede the late gap. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings.StationaryColumnCollar

open scoped Classical

theorem lateHelperCapFaceExports_four {P : Finset (Box 4)} (M : ℕ+) {C : ℕ}
    (hC : 0 < C) (emit : PrimitiveCapOutletEmitter P M C) :
    ∀ (early late : ℕ) (outer inner : HalfOpenLatticeBox 3) (selected : Fin 3 → Bool)
      (movie : Fin 4) (start : ℤ) (height : ℕ) (W : ℤ),
    let faces := availableFaces outer inner
    let patch (f : ↥faces) := facePatch outer inner selected f.val
    let normal (f : ↥faces) := f.val.1
    let helper (f : ↥faces) := nextAxis (normal f)
    let shortGap := max early C
    let wideGap := max late shortGap
    inner.IsNestedIn outer → 2 * C + (M : ℕ) ≤ height →
    (∀ j, 2 * (shortGap : ℤ) + 2 * (C : ℤ) + 2 * (M : ℤ) ≤ inner.upper j - inner.lower j) →
    (∀ j b, let a := annularGridInterval outer inner j (some b)
      a.2 - a.1 = 0 ∨ W ≤ a.2 - a.1 ∧ (M : ℤ) ∣ a.2 - a.1) →
    (∀ j, (j, selected j) ∈ faces) →
    3 * (wideGap : ℤ) + 4 * (C : ℤ) + 4 * (M : ℤ) ≤ W →
    ∃ Q : ↥faces → HalfOpenLatticeBox 4,
      (∀ f, let i := movie.succAbove (normal f)
        (Q f).lower i = (patch f).lower (normal f) ∧ (Q f).upper i = (patch f).upper (normal f) ∧
        (Q f).upper movie = start + (height : ℤ) ∧
        (∀ j ≠ i, (C : ℤ) ≤ (Q f).upper j - (Q f).lower j ∧ (Q f).upper j - (Q f).lower j < (C : ℤ) + (M : ℤ)) ∧
        (Q f).finsetCells ⊆ extrudedRegion movie start height (patch f).finsetCells ∧
        FiniteRegionTiling P (extrudedRegion movie start height (patch f).finsetCells \ (Q f).finsetCells)) ∧
      (∀ f j, j ≠ normal f → (patch f).lower j + (early : ℤ) ≤ (Q f).lower (movie.succAbove j) ∧
        (Q f).upper (movie.succAbove j) + (early : ℤ) ≤ (patch f).upper j) ∧
      (∀ f, let j := helper f
        outer.lower j + (late : ℤ) ≤ (Q f).lower (movie.succAbove j) ∧
        (Q f).upper (movie.succAbove j) + (late : ℤ) ≤ outer.upper j) ∧
      (∀ f, (projectedLatticeBox (Q f) movie).SeparatedBy inner (late : ℤ)) ∧
      Pairwise fun p q => (projectedLatticeBox (Q p) movie).SeparatedBy (projectedLatticeBox (Q q) movie) (late : ℤ) := by
  intro early late outer inner selected movie start height W faces patch normal helper shortGap wideGap hNest hHeight
    hInner hGap hSelected hW
  have hStepM : (0 : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr M.pos
  have hCZ : (0 : ℤ) < C := Int.ofNat_lt.mpr hC
  have hLate : (late : ℤ) ≤ wideGap := Int.ofNat_le.mpr (le_max_left _ _)
  have hEarly : (early : ℤ) ≤ shortGap := Int.ofNat_le.mpr (le_max_left _ _)
  have hShort : (shortGap : ℤ) ≤ wideGap := Int.ofNat_le.mpr (le_max_right _ _)
  have hCshort : (C : ℤ) ≤ shortGap := Int.ofNat_le.mpr (le_max_right _ _)
  let step := roundUpMultiple (M : ℕ) ((wideGap : ℤ) + (C : ℤ) + (M : ℤ))
  let small := roundUpMultiple (M : ℕ) (shortGap : ℤ)
  let inset (j : Fin 3) := roundUpMultiple (M : ℕ) ((if selected j then inner.upper j - inner.lower j else 0) + (wideGap : ℤ))
  let gap (f : ↥faces) (j : Fin 3) := if j = helper f then inset j + (if f.val.2 then step else 0) else small
  have hStep : (M : ℤ) ∣ step ∧ (wideGap : ℤ) + (C : ℤ) + (M : ℤ) ≤ step ∧
      step < (wideGap : ℤ) + (C : ℤ) + (M : ℤ) + (M : ℤ) :=
    roundUpMultiple_spec M.pos ((wideGap : ℤ) + (C : ℤ) + (M : ℤ))
  have hSmall : (M : ℤ) ∣ small ∧ (shortGap : ℤ) ≤ small ∧ small < (shortGap : ℤ) + (M : ℤ) :=
    roundUpMultiple_spec M.pos (shortGap : ℤ)
  have hInset (j : Fin 3) : (M : ℤ) ∣ inset j ∧
      (if selected j then inner.upper j - inner.lower j else 0) + (wideGap : ℤ) ≤ inset j ∧
      inset j < (if selected j then inner.upper j - inner.lower j else 0) + (wideGap : ℤ) + (M : ℤ) :=
    roundUpMultiple_spec M.pos
    ((if selected j then inner.upper j - inner.lower j else 0) + (wideGap : ℤ))
  have hOuterGap (f : Fin 3 × Bool) (hf : f ∈ faces) :
      let a := annularGridInterval outer inner f.1 (some f.2)
      W ≤ a.2 - a.1 ∧ (M : ℤ) ∣ a.2 - a.1 :=
    (hGap f.1 f.2).resolve_left (by have h := (Finset.mem_filter.mp hf).2; omega)
  have hNormal (f : ↥faces) : W ≤ (patch f).upper (normal f) - (patch f).lower (normal f) ∧
      (M : ℤ) ∣ (patch f).upper (normal f) - (patch f).lower (normal f) := by
    obtain ⟨hl, hu⟩ := facePatch_support outer inner selected f.val
    change W ≤ (facePatch outer inner selected f.val).upper f.val.1 - (facePatch outer inner selected f.val).lower f.val.1 ∧
      (M : ℤ) ∣ (facePatch outer inner selected f.val).upper f.val.1 - (facePatch outer inner selected f.val).lower f.val.1
    rw [hl, hu]
    exact hOuterGap f.val f.property
  have hHelper (f : ↥faces) :
      (patch f).lower (helper f) = (if selected (helper f) then inner.lower (helper f) else outer.lower (helper f)) ∧
      (patch f).upper (helper f) = (if selected (helper f) then outer.upper (helper f) else inner.upper (helper f)) := by
    simp [patch, helper, normal, facePatch, HalfOpenLatticeBox.axisSlab]
  have hLayout (f : ↥faces) (j : Fin 3) (hj : j ≠ normal f) :
      (shortGap : ℤ) ≤ gap f j ∧ (M : ℤ) ∣ gap f j ∧
      gap f j + (C : ℤ) + (M : ℤ) + (shortGap : ℤ) ≤ (patch f).upper j - (patch f).lower j := by
    by_cases he : j = helper f
    · subst j
      let j := helper f
      have hμ := hInset j
      have hLower := (hNest j).2.1
      have hExt := (hOuterGap (j, selected j) (hSelected j)).1
      have hRoom : (patch f).lower j = (if selected j then inner.lower j else outer.lower j) ∧
          (patch f).upper j = (if selected j then outer.upper j else inner.upper j) := hHelper f
      rw [show gap f (helper f) = inset (helper f) + (if f.val.2 then step else 0) from if_pos rfl]
      change (shortGap : ℤ) ≤ inset j + (if f.val.2 then step else 0) ∧
        (M : ℤ) ∣ inset j + (if f.val.2 then step else 0) ∧
        inset j + (if f.val.2 then step else 0) + (C : ℤ) + (M : ℤ) + (shortGap : ℤ) ≤
          (patch f).upper j - (patch f).lower j
      change (M : ℤ) ∣ inset j ∧ _ at hμ
      have hRaw : (if selected j then inner.upper j - inner.lower j else 0) + (wideGap : ℤ) ≤ inset j ∧
          inset j < (if selected j then inner.upper j - inner.lower j else 0) + (wideGap : ℤ) + (M : ℤ) := hμ.2
      show _ ∧ _ ∧ _
      cases hf : f.val.2 <;> cases hs : selected j <;>
        simp [hs, annularGridInterval] at hRoom hExt hRaw <;> try simp only [hf, Bool.false_eq_true, if_false, if_true, add_zero]
      all_goals
        refine ⟨by omega, ?_, by omega⟩
        first | exact hμ.1 | exact dvd_add hμ.1 hStep.1
    · obtain ⟨hl, hu⟩ := facePatch_inner_of_other outer inner selected f.val j hj he
      simp only [gap, if_neg he]
      change (patch f).lower j = inner.lower j at hl
      change (patch f).upper j = inner.upper j at hu
      rw [hl, hu]
      have hs := hInner j
      exact ⟨hSmall.2.1, hSmall.1, by omega⟩
  have hEmit (f : ↥faces) := emit (patch f) (normal f) movie start height (gap f)
    (by have hw := (hNormal f).1; omega)
    (hNormal f).2 hHeight
    (fun j hj => ⟨hCshort.trans (hLayout f j hj).1, (hLayout f j hj).2.1,
      by have hw := (hLayout f j hj).2.2; omega⟩)
  choose Q hQ using hEmit
  let source (f : ↥faces) := projectedLatticeBox (Q f) movie
  have hPositions (f : ↥faces) (j : Fin 3) (hj : j ≠ normal f) :
      (source f).lower j = (patch f).lower j + gap f j ∧
      (source f).upper j < (patch f).lower j + gap f j + (C : ℤ) + (M : ℤ) := by
    have hl := (hQ f).2.2.2.1 j hj
    have hu := ((hQ f).2.2.2.2.1 (movie.succAbove j)
      (fun he => hj (Fin.succAbove_right_injective he))).2
    change (source f).lower j - (patch f).lower j = gap f j at hl
    change (source f).upper j - (source f).lower j < (C : ℤ) + (M : ℤ) at hu
    exact ⟨by omega, by omega⟩
  have hClear (f : ↥faces) : let j := helper f
      (source f).upper j + (late : ℤ) ≤ inner.lower j ∨ inner.upper j + (late : ℤ) ≤ (source f).lower j := by
    let j := helper f
    change (source f).upper j + (late : ℤ) ≤ inner.lower j ∨ inner.upper j + (late : ℤ) ≤ (source f).lower j
    have hJ : j ≠ normal f := nextAxis_ne _
    have hs := hPositions f j hJ
    rw [show gap f j = inset j + (if f.val.2 then step else 0) from if_pos rfl] at hs
    have hμ := (hInset j).2
    have hRoom : (patch f).lower j = (if selected j then inner.lower j else outer.lower j) ∧
        (patch f).upper j = (if selected j then outer.upper j else inner.upper j) := hHelper f
    have hExt := (hOuterGap (j, selected j) (hSelected j)).1
    cases hs₀ : selected j <;> cases hf : f.val.2 <;>
      simp only [hs₀, hf, Bool.false_eq_true, if_false, if_true, add_zero, annularGridInterval] at hμ hRoom hExt hs
    all_goals first | exact Or.inl (by omega) | exact Or.inr (by omega)
  have hSrcNest (f : ↥faces) : (source f).IsNestedIn (patch f) := by
    intro j
    by_cases hj : j = normal f
    · subst j
      rw [show (source f).lower (normal f) = (patch f).lower (normal f) from (hQ f).1,
        show (source f).upper (normal f) = (patch f).upper (normal f) from (hQ f).2.1]
      have hw := (hNormal f).1
      exact ⟨le_rfl, by omega, le_rfl⟩
    · have hp := hPositions f j hj
      have hw := (hLayout f j hj).2.2
      have hl := (hLayout f j hj).1
      have hu := ((hQ f).2.2.2.2.1 (movie.succAbove j)
        (fun he => hj (Fin.succAbove_right_injective he))).1
      change (C : ℤ) ≤ (source f).upper j - (source f).lower j at hu
      omega
  have hPair := faceSources_separatedBy_of_orientation outer inner selected (fun f : ↥faces => f.val) source
    (late : ℤ) hSrcNest hClear
  refine ⟨Q, fun f => ⟨(hQ f).1, (hQ f).2.1, (hQ f).2.2.1, (hQ f).2.2.2.2.1,
    (hQ f).2.2.2.2.2.1, (hQ f).2.2.2.2.2.2⟩, ?_, ?_, fun f => ⟨helper f, hClear f⟩, hPair ?_⟩
  · intro f j hj
    have hp := hPositions f j hj
    have hl := (hLayout f j hj).1
    have hw := (hLayout f j hj).2.2
    change _ ≤ (source f).lower j ∧ (source f).upper j + _ ≤ _
    exact ⟨by omega, by omega⟩
  · intro f
    let j := helper f
    have hJ : j ≠ normal f := nextAxis_ne _
    have hp := hPositions f j hJ
    rw [show gap f j = inset j + (if f.val.2 then step else 0) from if_pos rfl] at hp
    have hμ := (hInset j).2
    have hRoom : (patch f).lower j = (if selected j then inner.lower j else outer.lower j) ∧
        (patch f).upper j = (if selected j then outer.upper j else inner.upper j) := hHelper f
    have hExt := (hOuterGap (j, selected j) (hSelected j)).1
    have hn := hNest j
    change outer.lower j + (late : ℤ) ≤ (source f).lower j ∧ (source f).upper j + (late : ℤ) ≤ outer.upper j
    cases hs : selected j <;> cases hf : f.val.2 <;>
      simp only [hs, hf, Bool.false_eq_true, if_false, if_true, add_zero, annularGridInterval] at hμ hRoom hExt hp
    all_goals exact ⟨by omega, by omega⟩
  · intro f g hne hn
    have hHelp : helper f = helper g := congrArg nextAxis hn
    let j := helper f
    change (source f).upper j + (late : ℤ) ≤ (source g).lower j ∨
      (source g).upper j + (late : ℤ) ≤ (source f).lower j
    have hf : j ≠ normal f := nextAxis_ne _
    have hn' : normal f = normal g := hn
    have hg : j ≠ normal g := hn' ▸ hf
    have hEdge : (patch f).lower j = (patch g).lower j := by
      change (patch f).lower (helper f) = (patch g).lower (helper f)
      rw [show (patch g).lower (helper f) = (patch g).lower (helper g) from congrArg _ hHelp,
        (hHelper f).1, (hHelper g).1, hHelp]
    have hp := hPositions f j hf
    have hq := hPositions g j hg
    rw [show gap f j = inset j + (if f.val.2 then step else 0) from if_pos rfl] at hp
    rw [show gap g j = inset j + (if g.val.2 then step else 0) from if_pos hHelp] at hq
    have hSides : f.val.2 ≠ g.val.2 := fun he => hne (Subtype.ext (Prod.ext hn he))
    cases hb : f.val.2 <;> cases hd : g.val.2 <;>
      simp only [hb, hd, Bool.false_eq_true, if_false, if_true, add_zero] at hp hq hSides
    · contradiction
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · contradiction



end ContinuousRectangleTilings.StationaryColumnCollar


