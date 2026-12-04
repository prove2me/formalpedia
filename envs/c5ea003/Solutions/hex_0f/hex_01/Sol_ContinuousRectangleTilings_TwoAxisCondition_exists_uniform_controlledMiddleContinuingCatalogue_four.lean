-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_controlledMiddleContinuingCatalogue_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:18:44.173985+00:00
-- url     : https://prove2.me/submissions/b8e389d6-8fa8-42a8-bf54-57689f6d319f

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_b2.hex_58.Def_RectangleTilingsFixedMeshPlaneChart
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_e0.hex_f6.Def_RectangleTilingsControlledMiddleContinuingCatalogue
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_70.hex_f2.Def_RectangleTilingsMiddleContinuingCatalogue
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_04.hex_81.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_unrestrictedContinuingFamily_four

/-! A common fixed residue grid in the interior is compatible with
arbitrary literal ambient walls. Only the first and last actual cut
gaps need their fixed minimum clearance. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace ContinuousRectangleTilings

theorem fixedGridWallCuts_gap (mesh : ℕ) (lo hi phase : ℤ) (levels : Finset ℤ)
    (hSpan : (mesh : ℤ) ≤ hi - lo)
    (hTag : ∀ x ∈ levels, x = lo ∨ x = hi ∨
      lo + (mesh : ℤ) ≤ x ∧ x + (mesh : ℤ) ≤ hi ∧ x ≡ phase [ZMOD (mesh : ℤ)]) :
    ∀ x y, x ∈ levels → y ∈ levels → x < y → (mesh : ℤ) ≤ y - x := by
  intro x y hx hy hxy
  have hm : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
  rcases hTag x hx with rfl | rfl | ⟨hxl, hxu, hxp⟩ <;>
    rcases hTag y hy with rfl | rfl | ⟨hyl, hyu, hyp⟩
  all_goals first | omega | exact Int.le_of_dvd (sub_pos.mpr hxy) (Int.modEq_iff_dvd.mp (hxp.trans hyp.symm))



end ContinuousRectangleTilings

/-! The actual finite common grid contains the two literal walls and
all fixed-phase lines at distance at least one mesh from them. It is
available before any rib is rounded and also when there are no ribs. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem wallTrimmedGridCuts_gap (lo hi phase : ℤ) (mesh : ℕ) (hSpan : (mesh : ℤ) ≤ hi - lo) :
    ∀ x y, x ∈ wallTrimmedGridCuts lo hi phase mesh → y ∈ wallTrimmedGridCuts lo hi phase mesh →
      x < y → (mesh : ℤ) ≤ y - x := by
  apply fixedGridWallCuts_gap mesh lo hi phase _ hSpan
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inl rfl
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inr (Or.inl rfl)
  obtain ⟨hBounds, hPhase⟩ := Finset.mem_filter.mp hx
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hBounds
  exact Or.inr (Or.inr ⟨hl, by omega, hPhase⟩)





end ContinuousRectangleTilings

end

/-! Select the literal normal window for a collector slot. A terminal that
retains its original endpoint margins lies in the central slab, including
when it meets an outer wall in its own normal direction. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



namespace SelectedLiteralPhaseWindow

variable {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}



theorem ordered (W : SelectedLiteralPhaseWindow A r pad) : W.start ≤ W.finish := by
  unfold finish
  omega







end SelectedLiteralPhaseWindow
end ContinuousRectangleTilings

end

/-! The actual fixed-grid enclosure already has the target solver's
required lateral widths and literal wall margins. The raw long axis
is unrestricted and is never treated as a bounded terminal.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem wallTrimmedGridCuts_wall_margins (lo hi phase x : ℤ) (fine : ℕ)
    (hSpan : (fine : ℤ) ≤ hi - lo) (hx : x ∈ wallTrimmedGridCuts lo hi phase fine) :
    (x = lo ∨ (fine : ℤ) ≤ x - lo) ∧ (x = hi ∨ (fine : ℤ) ≤ hi - x) := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨Or.inl rfl, Or.inr hSpan⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨Or.inr hSpan, Or.inl rfl⟩
  have hb := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
  exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

theorem fixedGridContinuing_targetGeometry {ι : Type}
    (A : HalfOpenLatticeBox 3) (I : Finset ι) (raw E : ι → HalfOpenLatticeBox 3)
    (axis : Fin 3) (phase : Site 3) (fine C : ℕ)
    (hFine : 0 < fine) (hFloor : 4 * C ≤ fine)
    (hSpan : ∀ j ≠ axis, (fine : ℤ) ≤ A.upper j - A.lower j)
    (hRaw : ∀ p ∈ I, ∀ j ≠ axis, (raw p).lower j < (raw p).upper j)
    (hNest : ∀ p ∈ I, (raw p).IsNestedIn (E p) ∧ (E p).IsNestedIn A)
    (hGrid : ∀ p ∈ I, ∀ j ≠ axis,
      (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine ∧
      (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine ∧
      (A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) :
    ∀ p ∈ I, (E p).IsNestedIn A ∧
      (∀ j ≠ axis, (C : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
      (∀ j ≠ axis, ((E p).lower j = A.lower j ∨ 4 * (C : ℤ) ≤ (E p).lower j - A.lower j) ∧
        ((E p).upper j = A.upper j ∨ 4 * (C : ℤ) ≤ A.upper j - (E p).upper j)) ∧
      (∀ j ≠ axis, A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j) := by
  have hFloorZ : 4 * (C : ℤ) ≤ fine := by exact_mod_cast hFloor
  intro p hp
  refine ⟨(hNest p hp).2, ?_, ?_, fun j hj => (hGrid p hp j hj).2.2⟩
  · intro j hj
    have hRawAt := hRaw p hp j hj
    have hInner := (hNest p hp).1 j
    have hPos : (E p).lower j < (E p).upper j := hInner.1.trans_lt (hRawAt.trans_le hInner.2.2)
    have hw := wallTrimmedGridCuts_gap (A.lower j) (A.upper j) (phase j) fine (hSpan j hj)
      ((E p).lower j) ((E p).upper j) (hGrid p hp j hj).1 (hGrid p hp j hj).2.1 hPos
    have hn := Int.natCast_nonneg C
    omega
  · intro j hj
    have hl := (wallTrimmedGridCuts_wall_margins (A.lower j) (A.upper j) (phase j) ((E p).lower j)
      fine (hSpan j hj) (hGrid p hp j hj).1).1
    have hu := (wallTrimmedGridCuts_wall_margins (A.lower j) (A.upper j) (phase j) ((E p).upper j)
      fine (hSpan j hj) (hGrid p hp j hj).2.1).2
    exact ⟨hl.imp id hFloorZ.trans, hu.imp id hFloorZ.trans⟩

end ContinuousRectangleTilings

end

/-! Actual continuing enclosures selected before the counted native spine.
Early normal wall gaps are independent of the late mesh. Near walls and
phase cuts are absorbed into the enclosure; the original raw union remains
literal. The full phase-cap and registry metadata are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 15000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical



theorem TwoAxisCondition.exists_uniform_controlledMiddleContinuingCatalogue_four_p2mProof_d8ec7ad15fcb {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ C fine : ℕ, 0 < fine → (M : ℕ) ∣ fine → 4 * C ≤ fine →
    ∀ {ι κ : Type} (A : HalfOpenLatticeBox 3) (I : Finset ι) (raw : ι → HalfOpenLatticeBox 3)
      (own helper : ι → Fin 3) (J : Finset κ) (registered : κ → HalfOpenLatticeBox 3)
      (movie : Fin 4) (r : CollectorPhaseGroup M) (pad : ℕ) (window : SelectedLiteralPhaseWindow A r pad)
      (time : ℤ) (height bound registeredGap earlyGap : ℕ),
    let loss := cutoff + 3 * fine + 2 * (pad + (M : ℕ)) + (cutoff + (M : ℕ)) + (M : ℕ) * (cutoff + 1)
    cutoff ≤ height → (M : ℕ) ∣ height →
    (∀ j ≠ r.1, (fine : ℤ) ≤ A.upper j - A.lower j) →
    2 * (((M : ℕ) * (cutoff + 1) : ℕ) : ℤ) ≤ window.finish - window.start →
    (∀ p ∈ I, (raw p).IsNestedIn A) →
    (∀ p ∈ I, ∀ j, (cutoff : ℤ) ≤ (raw p).upper j - (raw p).lower j) →
    (∀ p ∈ I, (M : ℤ) ∣ (raw p).upper (own p) - (raw p).lower (own p)) →
    (∀ p ∈ I, ∀ j ≠ own p, (raw p).upper j - (raw p).lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, helper p ≠ own p ∧ helper p ≠ r.1) →
    (∀ p ∈ I,
      ((raw p).lower (own p) = A.lower (own p) ∨ (cutoff : ℤ) ≤ (raw p).lower (own p) - A.lower (own p)) ∧
      ((raw p).upper (own p) = A.upper (own p) ∨ (cutoff : ℤ) ≤ A.upper (own p) - (raw p).upper (own p))) →
    (∀ p ∈ I, own p ≠ r.1 →
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ (raw p).lower (own p) - A.lower (own p) ∨
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ A.upper (own p) - (raw p).upper (own p)) →
    (∀ p ∈ I, ∀ j ≠ own p,
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ (raw p).lower j - A.lower j ∧
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ A.upper j - (raw p).upper j) →
    ((I : Set ι).Pairwise fun p q => (raw p).SeparatedBy (raw q) ((6 * C + 1 + loss + loss : ℕ) : ℤ)) →
    (∀ p ∈ I, ∀ q ∈ J, (raw p).SeparatedBy (registered q) ((registeredGap + loss : ℕ) : ℤ)) →
    Nonempty (ControlledMiddleContinuingCatalogue P M movie A I raw own J registered r window time height
      C fine registeredGap loss bound earlyGap) := by
  obtain ⟨cutoff, hCutoff, build⟩ := hP.exists_uniform_unrestrictedContinuingFamily_four
  refine ⟨cutoff, hCutoff, ?_⟩
  intro M hM C fine hFine hPeriod hFloor ι κ A I raw own helper J registered movie r pad window
    time height bound registeredGap earlyGap loss hHeight hHPeriod hSpan hWindow hNest hWidth hOwn hBound
    hHelper hOwnWall hFarOwn hShortWalls hPair hRegistered
  have hSmall : cutoff + 3 * fine ≤ 3 * fine + earlyGap + loss := by dsimp only [loss]; omega
  have hSmallZ := Int.ofNat_le.mpr hSmall
  have hCutZ := Int.natCast_pos.mpr hCutoff
  have hWall (p : ι) (hp : p ∈ I) (j : Fin 3) :
      ((raw p).lower j = A.lower j ∨ (cutoff : ℤ) ≤ (raw p).lower j - A.lower j) ∧
      ((raw p).upper j = A.upper j ∨ (cutoff : ℤ) ≤ A.upper j - (raw p).upper j) := by
    by_cases h : j = own p
    · subst j
      exact hOwnWall p hp
    · have h := hShortWalls p hp j h
      have hC : (cutoff : ℤ) ≤ ((3 * fine + earlyGap + loss : ℕ) : ℤ) :=
        (Int.ofNat_le.mpr (by omega : cutoff ≤ cutoff + 3 * fine)).trans hSmallZ
      exact ⟨Or.inr (hC.trans h.1), Or.inr (hC.trans h.2)⟩
  have hHelperWall (p : ι) (hp : p ∈ I) :=
    And.intro (hSmallZ.trans (hShortWalls p hp (helper p) (hHelper p hp).1).1)
      (hSmallZ.trans (hShortWalls p hp (helper p) (hHelper p hp).1).2)
  have hHelpers (p : ι) (hp : p ∈ I) : helper p ≠ own p ∧ helper p ≠ r.1 ∧
      A.lower (helper p) < (raw p).lower (helper p) ∧ (raw p).upper (helper p) < A.upper (helper p) := by
    have h := hHelperWall p hp
    have hb : 0 < ((cutoff + 3 * fine : ℕ) : ℤ) := by omega
    exact ⟨(hHelper p hp).1, (hHelper p hp).2, by omega, by omega⟩
  have hFar (p : ι) (hp : p ∈ I) (j : Fin 3) (hj : j ≠ r.1) :
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ (raw p).lower j - A.lower j ∨
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ A.upper j - (raw p).upper j := by
    by_cases h : j = own p
    · subst j
      exact hFarOwn p hp hj
    · exact Or.inl (hSmallZ.trans (hShortWalls p hp j h).1)
  have hFinishPhase : window.finish ≡ window.start [ZMOD (M : ℤ)] := window.finishPhase.trans window.startPhase.symm
  obtain ⟨E, hE, hGrid, _, hGrow, hEWidth, hPairE, hAvoid, hRaw, hShell⟩ :=
    build M hM fine hFine hPeriod A movie r.1 A.lower time height window.start window.finish window.start
      bound (6 * C + 1) registeredGap (pad + (M : ℕ)) I raw own helper J registered
      hHeight hHPeriod window.startInside window.finishInside window.ordered (Int.ModEq.refl _) hFinishPhase
      hNest hWidth hOwn hBound hHelpers hWall hHelperWall hFar hWindow
      window.lowerDepth.le window.upperDepth.le hPair hRegistered
  have hPositive (p : ι) (hp : p ∈ I) (j : Fin 3) (_hj : j ≠ r.1) : (raw p).lower j < (raw p).upper j := by
    have hw := hWidth p hp j
    omega
  have hGeometry := fixedGridContinuing_targetGeometry A I raw E r.1 A.lower fine C hFine hFloor hSpan hPositive
    (fun p hp => ⟨(hE p hp).1, (hE p hp).2.1⟩) hGrid
  let data : MiddleContinuingCatalogue P M movie A I raw J registered r window time height C fine registeredGap := {
    E := E
    contains := fun p hp => (hE p hp).1
    phased := fun p hp => ⟨(hE p hp).2.1, (hE p hp).2.2.1, (hE p hp).2.2.2.1,
      helper p, (hHelper p hp).2, (hE p hp).2.2.2.2.2.2⟩
    targetGeometry := hGeometry
    grid := fun p hp j hj => ⟨(hGrid p hp j hj).1, (hGrid p hp j hj).2.1⟩
    pair := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hPairE
    avoids := hAvoid
    raw_subset := hRaw
    shell := hShell }
  refine ⟨{
    data := data
    cap := fun p hp => ⟨(hE p hp).2.2.2.2.1, (hE p hp).2.2.2.2.2.1⟩
    growth := hGrow
    short_width := hEWidth
    short_walls := ?_ }⟩
  intro p hp j hj
  have hg := hGrow p hp j
  have hw := hShortWalls p hp j hj
  change A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (E p).lower j ∧
    (E p).upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j
  push_cast only [Nat.cast_add] at hw ⊢
  omega

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_controlledMiddleContinuingCatalogue_four_p2mProof_d8ec7ad15fcb := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_controlledMiddleContinuingCatalogue_four_p2mProof_d8ec7ad15fcb
