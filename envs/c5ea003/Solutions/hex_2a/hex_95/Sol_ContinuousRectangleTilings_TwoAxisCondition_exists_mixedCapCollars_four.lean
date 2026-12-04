-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_mixedCapCollars_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:48:54.428294+00:00
-- url     : https://prove2.me/submissions/25aa7e2f-5241-400b-b57c-093a0f48984e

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
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_25.hex_27.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_separated_runCapCollars_four
import Theorems.hex_f9.hex_fe.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_boundedCapCollar_four

/-! Actual projected geometry of cap-attached scheduled run wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

theorem ProjectedRodExterior.nonspanning_two_of_short_sides
    (ambient inner : HalfOpenLatticeBox 3) (normal : Fin 3) (bound : ℤ)
    (hNest : inner.IsNestedIn ambient)
    (hShort : ∀ j ≠ normal, inner.upper j - inner.lower j ≤ bound)
    (hAmbient : ∀ j, bound < ambient.upper j - ambient.lower j) :
    ProjectedRodExterior.NonspanningTwo ambient inner := by
  have hGap (j : Fin 3) (hj : j ≠ normal) :
      ambient.lower j < inner.lower j ∨ inner.upper j < ambient.upper j := by
    have hn := hNest j
    have hs := hShort j hj
    have ha := hAmbient j
    omega
  refine ⟨normal.succAbove (0 : Fin 2), normal.succAbove (1 : Fin 2), ?_,
    hGap _ (Fin.succAbove_ne _ _), hGap _ (Fin.succAbove_ne _ _)⟩
  intro he
  have hh : (0 : Fin 2) = 1 := Fin.succAbove_right_injective he
  cases hh

/-- The actual late outer run enclosure remains nonspanning when its
two short sides grow by the stated physical reach. Its normal length
is unrestricted, including when it absorbs a small gap to a wall. -/
theorem runCapEnclosure_nonspanning_two (ambient inner outer : HalfOpenLatticeBox 3)
    (normal : Fin 3) (bound reach : ℕ) (hNest : outer.IsNestedIn ambient)
    (hShort : ∀ j ≠ normal, inner.upper j - inner.lower j ≤ (bound : ℤ))
    (hGrow : ∀ j, inner.lower j - outer.lower j ≤ (reach : ℤ) ∧
      outer.upper j - inner.upper j ≤ (reach : ℤ))
    (hAmbient : ∀ j, ((bound + 2 * reach : ℕ) : ℤ) < ambient.upper j - ambient.lower j) :
    ProjectedRodExterior.NonspanningTwo ambient outer := by
  apply ProjectedRodExterior.nonspanning_two_of_short_sides ambient outer normal
    ((bound + 2 * reach : ℕ) : ℤ) hNest
  · intro j hj
    have hs := hShort j hj
    have hg := hGrow j
    push_cast
    omega
  · exact hAmbient

namespace ScheduledRunReserve

variable {A B W : HalfOpenLatticeBox 4} {movie normal : Fin 4}
variable {bottom top expansion : ℕ} {band : EventInterval}







end ScheduledRunReserve

end ContinuousRectangleTilings

end

/-! Every available annular face has the literal chosen collar width. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open StationaryColumnCollar

theorem CapCollarPrimitives.normal_width_of_ambientColumnCollar
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {start : ℤ} {height width : ℕ}
    {radius space : ℤ} {A F : HalfOpenLatticeBox 3}
    (S : CapCollarPrimitives P M movie start height radius space (ambientColumnCollar A F width) F)
    (p : Fin S.count) :
    (S.box p).upper (S.normal p) - (S.box p).lower (S.normal p) = (width : ℤ) := by
  let j := S.normal p
  have hp := S.normal_pos p
  have h := S.normal_bounds p
  change (S.box p).lower j = (annularGridInterval (ambientColumnCollar A F width) F j (some (S.side p))).1 ∧
    (S.box p).upper j = (annularGridInterval (ambientColumnCollar A F width) F j (some (S.side p))).2 at h
  change (S.box p).upper j - (S.box p).lower j = _
  change (S.box p).lower j < (S.box p).upper j at hp
  rw [h.1, h.2] at hp ⊢
  cases hs : S.side p
  · simp only [hs, annularGridInterval, ambientColumnCollar] at hp ⊢
    by_cases h : F.lower j = A.lower j
    · simp only [if_pos h] at hp
      omega
    · rw [if_neg h]
      omega
  · simp only [hs, annularGridInterval, ambientColumnCollar] at hp ⊢
    by_cases h : F.upper j = A.upper j
    · simp only [if_pos h] at hp
      omega
    · rw [if_neg h]
      omega

end ContinuousRectangleTilings

/-! A simultaneous physical cap inventory with bounded columns and
literal long run wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000

noncomputable section

namespace ContinuousRectangleTilings

open StationaryColumnCollar





theorem TwoAxisCondition.exists_mixedCapCollars_four_p2mProof_4134bb48cdec {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (radius : ℤ) (hRadius : 0 ≤ radius) (pad : ℕ) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ {ι κ : Type} (I : Finset ι) (J : Finset κ) (B : HalfOpenLatticeBox 3)
        (F : ι → HalfOpenLatticeBox 3) (R : κ → HalfOpenLatticeBox 3) (normal : κ → Fin 3)
        (start : ℤ) (height W coarse bound : ℕ) (space : ℤ),
      minimum ≤ height → max minimum (max pad coarse) ≤ W → (M : ℕ) ∣ W → 0 ≤ space →
      space + 2 * radius + (M : ℤ) < (W : ℤ) →
      (∀ j, ((bound + 2 * (W + 4 * coarse) + 1 : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p ∈ I, (F p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (F p).upper j - (F p).lower j ∧
        (F p).upper j - (F p).lower j ≤ (bound : ℤ)) →
      (∀ p ∈ I, ∀ j,
        ((F p).lower j = B.lower j ∨ ((W + max (4 * coarse) pad : ℕ) : ℤ) ≤ (F p).lower j - B.lower j) ∧
        ((F p).upper j = B.upper j ∨ ((W + max (4 * coarse) pad : ℕ) : ℤ) ≤ B.upper j - (F p).upper j)) →
      (∀ p ∈ J, (R p).IsNestedIn B) →
      (∀ p ∈ J, ∀ j, (minimum : ℤ) ≤ (R p).upper j - (R p).lower j) →
      (∀ p ∈ J, ∀ j ≠ normal p, (R p).upper j - (R p).lower j ≤ (bound : ℤ)) →
      (∀ p ∈ J, ∀ j, (M : ℤ) ∣ (R p).upper j - (R p).lower j) →
      (∀ p ∈ J, ∀ j, let need : ℤ := ((if j = normal p then minimum else W + 4 * coarse : ℕ) : ℤ)
        ((R p).lower j = B.lower j ∨ need ≤ (R p).lower j - B.lower j) ∧
        ((R p).upper j = B.upper j ∨ need ≤ B.upper j - (R p).upper j)) →
      let raw := Sum.elim F R
      ((I.disjSum J : Set (ι ⊕ κ)).Pairwise fun p q => (raw p).SeparatedBy (raw q)
        (((6 * coarse + 1) + 2 * (W + 4 * coarse) : ℕ) : ℤ)) →
      ∃ C : MixedCapCollars P M movie B (I.disjSum J) raw start height pad coarse radius space,
        C.GrowsWithin ((W + 4 * coarse : ℕ) : ℤ) ∧
          ∀ p (hp : p ∈ J), (C.collars ⟨.inr p, Finset.inr_mem_disjSum.mpr hp⟩).count = 0 := by
  classical
  obtain ⟨mF, hMF, bounded⟩ := hP.exists_boundedCapCollar_four M hM radius hRadius pad
  obtain ⟨mR, runs⟩ := hP.exists_separated_runCapCollars_four M hM movie
  let minimum := max mF mR
  have hFMin : mF ≤ minimum := le_max_left _ _
  have hRMin : mR ≤ minimum := le_max_right _ _
  refine ⟨minimum, hMF.trans_le hFMin, ?_⟩
  intro ι κ I J B F R normal start height W coarse bound space hHeight hW hPer hSpace hWide hB
    hF hFW hFFace hR hRW hRShort hRPer hRFace raw hSeparated
  have hminW : minimum ≤ W := (le_max_left _ _).trans hW
  have hPadW : max pad coarse ≤ W := (le_max_right _ _).trans hW
  have hWall (p : κ) (hp : p ∈ J) (j : Fin 3) :
      let need : ℤ := ((if j = normal p then mR else W + 4 * coarse : ℕ) : ℤ)
      ((R p).lower j = B.lower j ∨ need ≤ (R p).lower j - B.lower j) ∧
      ((R p).upper j = B.upper j ∨ need ≤ B.upper j - (R p).upper j) := by
    have h := hRFace p hp j
    by_cases hj : j = normal p
    · simp only [hj, if_true] at h ⊢
      have hh := Int.ofNat_le.mpr hRMin
      exact ⟨h.1.imp_right (hh.trans), h.2.imp_right (hh.trans)⟩
    · simpa only [hj, if_false] using h
  have hRunSep : (J : Set κ).Pairwise fun r q => (R r).SeparatedBy (R q)
      ((1 + 2 * (W + 4 * coarse) : ℕ) : ℤ) := by
    intro r hr q hq hn
    exact (hSeparated (Finset.inr_mem_disjSum.mpr hr) (Finset.inr_mem_disjSum.mpr hq)
      (fun h => hn (Sum.inr_injective h))).lower_gap (by push_cast; omega)
  obtain ⟨S, hSN, hSF, hSP, hSWall, hSGrow, hSNonspan, _, hSProtect, hSFill, _⟩ :=
    runs J B R normal W (4 * coarse) bound (hRMin.trans hminW) hPer hB hR
      (fun p hp j => (Int.ofNat_le.mpr hRMin).trans (hRW p hp j)) hRShort hRPer hWall hRunSep
  let E₀ (p : ι) := ambientColumnCollar B (F p) W
  have boundedData (p : ↥I) := bounded B (F p) movie start height W (4 * coarse) space (hF p p.property)
    (fun j => (Int.ofNat_le.mpr hFMin).trans (hFW p p.property j).1)
    (fun j => by have hi := (hFW p p.property j).2; have hA := hB j; omega)
    (hFFace p p.property) hPer (hFMin.trans hminW) (hFMin.trans hHeight) hSpace hWide
  have localPorts (p : ↥I) := (boundedData p).2.2.2.2.2.2
  choose c hC using localPorts
  let E := Sum.elim E₀ S
  have growth (p : ι ⊕ κ) (hp : p ∈ I.disjSum J) (j : Fin 3) :
      (raw p).lower j - (E p).lower j ≤ ((W + 4 * coarse : ℕ) : ℤ) ∧
      (E p).upper j - (raw p).upper j ≤ ((W + 4 * coarse : ℕ) : ℤ) := by
    cases p with
    | inl p =>
        have h := (boundedData ⟨p, Finset.inl_mem_disjSum.mp hp⟩).2.2.2.1 j
        have hw : (W : ℤ) ≤ ((W + 4 * coarse : ℕ) : ℤ) := by push_cast; omega
        exact ⟨h.1.trans hw, h.2.trans hw⟩
    | inr p => exact hSGrow p (Finset.inr_mem_disjSum.mp hp) j
  have width (p : ι ⊕ κ) (hp : p ∈ I.disjSum J) (j : Fin 3) :
      (W : ℤ) ≤ (E p).upper j - (E p).lower j := by
    cases p with
    | inl p => exact (boundedData ⟨p, Finset.inl_mem_disjSum.mp hp⟩).2.2.1 j
    | inr p => exact hSF p (Finset.inr_mem_disjSum.mp hp) j
  have nest (p : ι ⊕ κ) (hp : p ∈ I.disjSum J) : (E p).IsNestedIn B := by
    cases p with
    | inl p => exact (boundedData ⟨p, Finset.inl_mem_disjSum.mp hp⟩).2.1
    | inr p => exact (hSN p (Finset.inr_mem_disjSum.mp hp)).2
  have wall (p : ι ⊕ κ) (hp : p ∈ I.disjSum J) (j : Fin 3) :
      ((E p).lower j = B.lower j ∨ 4 * (coarse : ℤ) ≤ (E p).lower j - B.lower j) ∧
      ((E p).upper j = B.upper j ∨ 4 * (coarse : ℤ) ≤ B.upper j - (E p).upper j) := by
    have h :
        ((E p).lower j = B.lower j ∨ ((4 * coarse : ℕ) : ℤ) ≤ (E p).lower j - B.lower j) ∧
        ((E p).upper j = B.upper j ∨ ((4 * coarse : ℕ) : ℤ) ≤ B.upper j - (E p).upper j) := by
      cases p with
      | inl p => exact (boundedData ⟨p, Finset.inl_mem_disjSum.mp hp⟩).2.2.2.2.1 j
      | inr p => exact hSWall p (Finset.inr_mem_disjSum.mp hp) j
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  let collars (q : ↥(I.disjSum J)) :
      CapCollarPrimitives P M movie start height radius space (E q.val) (raw q.val) := by
    obtain ⟨p, hp⟩ := q
    cases p with
    | inl p => exact c ⟨p, Finset.inl_mem_disjSum.mp hp⟩
    | inr p =>
        have hmem := Finset.inr_mem_disjSum.mp hp
        let a := (normal p).succAbove (0 : Fin 2)
        exact CapCollarPrimitives.of_periodicShell (S p) (R p) (hSN p hmem).1
          ⟨a, hRPer p hmem a⟩ ⟨a, hSP p hmem a (Fin.succAbove_ne _ _)⟩
          (hSFill p hmem start height (hRMin.trans hHeight))
  refine ⟨{
    outer := E
    inner := ?_
    nested := nest
    fat := fun p hp j => (Int.ofNat_le.mpr hPadW).trans (width p hp j)
    nonspanning := ?_
    wall_lower := fun p hp j => (wall p hp j).1
    wall_upper := fun p hp j => (wall p hp j).2
    separated := ?_
    collars := collars
    port_wall := ?_
    port_width := ?_
    outside := ?_ }, growth, fun _ _ => rfl⟩
  · intro p hp
    cases p with
    | inl p => exact (boundedData ⟨p, Finset.inl_mem_disjSum.mp hp⟩).1
    | inr p => exact (hSN p (Finset.inr_mem_disjSum.mp hp)).1
  · intro p hp
    cases p with
    | inl p =>
        apply runCapEnclosure_nonspanning_two B (F p) (E (.inl p)) 0 bound (W + 4 * coarse)
          (nest _ hp) (fun j _ => (hFW p (Finset.inl_mem_disjSum.mp hp) j).2) (growth _ hp)
        intro j
        have h := hB j
        push_cast at h ⊢
        omega
    | inr p => exact hSNonspan p (Finset.inr_mem_disjSum.mp hp)
  · intro p hp q hq hne
    apply HalfOpenLatticeBox.SeparatedBy.expanded_both (left := ((W + 4 * coarse : ℕ) : ℤ))
      (right := ((W + 4 * coarse : ℕ) : ℤ)) ?_ (growth p hp) (growth q hq)
    have h := hSeparated hp hq hne
    push_cast at h ⊢
    convert h using 1
    ring
  · intro q p
    obtain ⟨r, hr⟩ := q
    cases r with
    | inl r => exact hC ⟨r, Finset.inl_mem_disjSum.mp hr⟩ p
    | inr r =>
        exact Fin.elim0 p
  · intro q p
    obtain ⟨r, hr⟩ := q
    cases r with
    | inl r =>
        let T := c ⟨r, Finset.inl_mem_disjSum.mp hr⟩
        change (pad : ℤ) ≤ (T.box p).upper (T.normal p) - (T.box p).lower (T.normal p)
        rw [T.normal_width_of_ambientColumnCollar p]
        exact Int.ofNat_le.mpr ((le_max_left pad coarse).trans hPadW)
    | inr r => exact Fin.elim0 p
  · intro p hp Q hQ hP hSep
    cases p with
    | inl p => exact (boundedData ⟨p, Finset.inl_mem_disjSum.mp hp⟩).2.2.2.2.2.1 Q hQ hP hSep
    | inr p =>
        have h := hSProtect p (Finset.inr_mem_disjSum.mp hp) Q hQ hP hSep
        have hm : (0 : ℤ) ≤ (M : ℤ) := by positivity
        exact h.lower_gap (by omega)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_mixedCapCollars_four_p2mProof_4134bb48cdec := @ContinuousRectangleTilings.TwoAxisCondition.exists_mixedCapCollars_four_p2mProof_4134bb48cdec
