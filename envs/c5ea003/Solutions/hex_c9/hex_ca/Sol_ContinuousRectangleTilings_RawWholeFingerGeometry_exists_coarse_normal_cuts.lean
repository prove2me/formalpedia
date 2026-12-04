-- Prove2me | solution 1 for ContinuousRectangleTilings.RawWholeFingerGeometry.exists_coarse_normal_cuts
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:23:11.396802+00:00
-- url     : https://prove2.me/submissions/396fa8e0-c7be-4d06-bdac-6df00ceb766e

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Theorems.hex_6a.hex_7f.Thm_ContinuousRectangleTilings_exists_boundaryControlledRegularEnclosures

/-! Boundary and nonspanning geometry retained by regular foreign enclosures. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem regularBoxEnclosure_nested_of_ordered {d C : ℕ} (hC : 0 < C)
    (B : HalfOpenLatticeBox d) (lo hi : Fin d → ℕ)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hlo : ∀ j, lo j ≤ regularBoxWidth B j / C)
    (hhi : ∀ j, hi j ≤ regularBoxWidth B j / C)
    (hOrder : ∀ j, (regularBoxEnclosure B C lo hi).lower j ≤ (regularBoxEnclosure B C lo hi).upper j) :
    (regularBoxEnclosure B C lo hi).IsNestedIn B := by
  intro j
  have hm := (regularIntervalCut_strictMonoOn (B.lower j) (regularBoxWidth B j) C hC).monotoneOn
  have hl := hm (Nat.zero_le _) (hlo j) (Nat.zero_le (lo j))
  have hu := hm (hhi j) (le_refl (regularBoxWidth B j / C)) (hhi j)
  rw [regularIntervalCut_start _ _ _ hC (regularBoxWidth_ge B C hB j)] at hl
  rw [regularIntervalCut_end, regularBoxWidth_cast B C hB j] at hu
  exact ⟨hl, hOrder j, by change regularIntervalCut _ _ _ _ ≤ B.upper j; omega⟩





end ContinuousRectangleTilings

end

/-! Coarse clipped grids preserve the original period without matching the coarse period at both ends. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem regularIntervalCut_modEq_of_dvd (start : ℤ) (N C k M : ℕ)
    (hN : M ∣ N) (hC : M ∣ C) :
    regularIntervalCut start N C k ≡ start [ZMOD (M : ℤ)] := by
  unfold regularIntervalCut
  split
  · have hd : M ∣ k * C := dvd_mul_of_dvd_right hC k
    have hp : ((k * C : ℕ) : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hd)
    simpa only [add_zero] using (Int.ModEq.refl start).add hp
  · have hp : (N : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hN)
    simpa only [add_zero] using (Int.ModEq.refl start).add hp

theorem regularBoxEnclosure_modEq_axis {d : ℕ} (B : HalfOpenLatticeBox d)
    (axis : Fin d) (M C : ℕ) (lower upper : Fin d → ℕ)
    (hOrder : B.lower axis ≤ B.upper axis) (hC : M ∣ C)
    (hEnd : B.upper axis ≡ B.lower axis [ZMOD (M : ℤ)]) :
    (regularBoxEnclosure B C lower upper).lower axis ≡ B.lower axis [ZMOD (M : ℤ)] ∧
      (regularBoxEnclosure B C lower upper).upper axis ≡ B.lower axis [ZMOD (M : ℤ)] := by
  have hWidth : (M : ℤ) ∣ B.upper axis - B.lower axis := by
    apply Int.modEq_zero_iff_dvd.mp
    simpa only [sub_self] using hEnd.sub (Int.ModEq.refl (B.lower axis))
  have hWidthNat : M ∣ regularBoxWidth B axis := by
    apply Int.natCast_dvd_natCast.mp
    simpa only [regularBoxWidth, Int.toNat_of_nonneg (sub_nonneg.mpr hOrder)] using hWidth
  exact ⟨regularIntervalCut_modEq_of_dvd _ _ _ _ _ hWidthNat hC,
    regularIntervalCut_modEq_of_dvd _ _ _ _ _ hWidthNat hC⟩

end ContinuousRectangleTilings

end

/-! A literal source interval acquires coarse regular endpoints while retaining its original period. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_phaseRegularIntervalEnclosure (lo hi a b : ℤ) (C M : ℕ) (hC : 0 < C)
    (hInside : lo ≤ a ∧ a ≤ b ∧ b ≤ hi) (hWidth : (C : ℤ) ≤ b - a)
    (hLower : a = lo ∨ (C : ℤ) ≤ a - lo)
    (hUpper : b = hi ∨ (C : ℤ) ≤ hi - b)
    (hPeriod : M ∣ C) (hPhase : hi ≡ lo [ZMOD (M : ℤ)]) :
    ∃ l r : ℕ, l ≤ (hi - lo).toNat / C ∧ r ≤ (hi - lo).toNat / C ∧
      let left := regularIntervalCut lo (hi - lo).toNat C l
      let right := regularIntervalCut lo (hi - lo).toNat C r
      lo ≤ left ∧ left ≤ a ∧ b ≤ right ∧ right ≤ hi ∧ (C : ℤ) ≤ right - left ∧
      a - left ≤ 3 * (C : ℤ) ∧ right - b ≤ 3 * (C : ℤ) ∧
      left ≡ lo [ZMOD (M : ℤ)] ∧ right ≡ lo [ZMOD (M : ℤ)] ∧
      (4 * (C : ℤ) ≤ a - lo → lo < left) ∧
      (4 * (C : ℤ) ≤ hi - b → right < hi) := by
  classical
  let ambient : HalfOpenLatticeBox 1 := ⟨fun _ => lo, fun _ => hi⟩
  let source : Unit → HalfOpenLatticeBox 1 := fun _ => ⟨fun _ => a, fun _ => b⟩
  have hAmbient : ∀ j, (C : ℤ) ≤ ambient.upper j - ambient.lower j := fun _ => by dsimp [ambient]; omega
  obtain ⟨lower, upper, hLowerIndex, hUpperIndex, hContains, hLowerPad, hUpperPad, _, _⟩ :=
    exists_boundaryControlledRegularEnclosures hC ambient (Finset.univ : Finset Unit) source hAmbient
      (fun _ _ _ => hInside) (fun _ _ _ => hLower) (fun _ _ _ => hUpper)
  let enclosure := regularBoxEnclosure ambient C (lower ()) (upper ())
  have hn : enclosure.lower 0 ≤ a ∧ a ≤ b ∧ b ≤ enclosure.upper 0 := hContains () (Finset.mem_univ _) 0
  have hl : a - enclosure.lower 0 ≤ 3 * (C : ℤ) := (hLowerPad () (Finset.mem_univ _) 0).2
  have hu : enclosure.upper 0 - b ≤ 3 * (C : ℤ) := (hUpperPad () (Finset.mem_univ _) 0).2
  have hOrder : ∀ j, enclosure.lower j ≤ enclosure.upper j := by
    intro j
    have hh := hContains () (Finset.mem_univ _) j
    exact hh.1.trans (hh.2.1.trans hh.2.2)
  have hNested := regularBoxEnclosure_nested_of_ordered hC ambient (lower ()) (upper ()) hAmbient
    (hLowerIndex ()) (hUpperIndex ()) hOrder
  have hBounds := hNested 0
  have hp := regularBoxEnclosure_modEq_axis ambient 0 M C (lower ()) (upper ())
    (by dsimp [ambient]; omega) hPeriod hPhase
  refine ⟨lower () 0, upper () 0, hLowerIndex () 0, hUpperIndex () 0, ?_⟩
  change lo ≤ enclosure.lower 0 ∧ enclosure.lower 0 ≤ a ∧ b ≤ enclosure.upper 0 ∧ enclosure.upper 0 ≤ hi ∧
    (C : ℤ) ≤ enclosure.upper 0 - enclosure.lower 0 ∧ a - enclosure.lower 0 ≤ 3 * (C : ℤ) ∧
    enclosure.upper 0 - b ≤ 3 * (C : ℤ) ∧ enclosure.lower 0 ≡ lo [ZMOD (M : ℤ)] ∧
    enclosure.upper 0 ≡ lo [ZMOD (M : ℤ)] ∧ (4 * (C : ℤ) ≤ a - lo → lo < enclosure.lower 0) ∧
    (4 * (C : ℤ) ≤ hi - b → enclosure.upper 0 < hi)
  have hPos : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  exact ⟨hBounds.1, hn.1, hn.2.2, hBounds.2.2, by omega, hl, hu, hp.1, hp.2, by omega, by omega⟩

end ContinuousRectangleTilings

end

/-! Actual whole fingers admit late normal grid cuts without a late normal ambient congruence. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

theorem RawWholeFingerGeometry.exists_coarse_normal_cuts_p2mProof_fcdda43c5c31 {κ : Type}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (hNormalLoss : ∀ i, (physical i).lower 0 - (room i).lower 0 < (wholeFingerExpansion mesh capDepth : ℤ) ∧
      (room i).upper 0 - (physical i).upper 0 < (wholeFingerExpansion mesh capDepth : ℤ))
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0)
    (hCapLo : lo - ambient.lower 0 ≤ (capDepth : ℤ))
    (hCapHi : ambient.upper 0 - hi ≤ (capDepth : ℤ))
    (hLower : ∀ i, (physical i).lower 0 = ambient.lower 0 ∨
      ((2 * capDepth + 10 * (mesh : ℕ) : ℕ) : ℤ) ≤ (physical i).lower 0 - ambient.lower 0)
    (hUpper : ∀ i, (physical i).upper 0 = ambient.upper 0 ∨
      ((2 * capDepth + 10 * (mesh : ℕ) : ℕ) : ℤ) ≤ ambient.upper 0 - (physical i).upper 0)
    (hPeriod : normalPeriod ∣ (mesh : ℕ))
    (hLoPhase : lo ≡ phase [ZMOD (normalPeriod : ℤ)])
    (hHiPhase : hi ≡ phase [ZMOD (normalPeriod : ℤ)]) :
    ∃ lower upper : κ → ℕ, ∀ i,
      lower i ≤ (hi - lo).toNat / (mesh : ℕ) ∧ upper i ≤ (hi - lo).toNat / (mesh : ℕ) ∧
      let left := regularIntervalCut lo (hi - lo).toNat mesh (lower i)
      let right := regularIntervalCut lo (hi - lo).toNat mesh (upper i)
      lo ≤ left ∧ left ≤ max lo ((room i).lower 0) ∧ min hi ((room i).upper 0) ≤ right ∧ right ≤ hi ∧
      (mesh : ℤ) ≤ right - left ∧
      max lo ((room i).lower 0) - left ≤ 3 * (mesh : ℤ) ∧
      right - min hi ((room i).upper 0) ≤ 3 * (mesh : ℤ) ∧
      left ≡ phase [ZMOD (normalPeriod : ℤ)] ∧ right ≡ phase [ZMOD (normalPeriod : ℤ)] ∧
      ((physical i).lower 0 ≠ ambient.lower 0 → lo < left) ∧
      ((physical i).upper 0 ≠ ambient.upper 0 → right < hi) := by
  classical
  have hLocal (i : κ) : ∃ l r : ℕ, l ≤ (hi - lo).toNat / (mesh : ℕ) ∧ r ≤ (hi - lo).toNat / (mesh : ℕ) ∧
      let left := regularIntervalCut lo (hi - lo).toNat mesh l
      let right := regularIntervalCut lo (hi - lo).toNat mesh r
      lo ≤ left ∧ left ≤ max lo ((room i).lower 0) ∧ min hi ((room i).upper 0) ≤ right ∧ right ≤ hi ∧
      (mesh : ℤ) ≤ right - left ∧
      max lo ((room i).lower 0) - left ≤ 3 * (mesh : ℤ) ∧
      right - min hi ((room i).upper 0) ≤ 3 * (mesh : ℤ) ∧
      left ≡ phase [ZMOD (normalPeriod : ℤ)] ∧ right ≡ phase [ZMOD (normalPeriod : ℤ)] ∧
      ((physical i).lower 0 ≠ ambient.lower 0 → lo < left) ∧
      ((physical i).upper 0 ≠ ambient.upper 0 → right < hi) := by
    have hPositive : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
    have hDepth := G.innerDepth i
    have hLowerGap : (physical i).lower 0 ≠ ambient.lower 0 →
        4 * (mesh : ℤ) ≤ max lo ((room i).lower 0) - lo := by
      intro hn
      have hh := (hLower i).resolve_left hn
      have hl := (hNormalLoss i).1
      have hm := le_max_right lo ((room i).lower 0)
      dsimp [wholeFingerExpansion] at hl
      push_cast at hh hl
      omega
    have hUpperGap : (physical i).upper 0 ≠ ambient.upper 0 →
        4 * (mesh : ℤ) ≤ hi - min hi ((room i).upper 0) := by
      intro hn
      have hh := (hUpper i).resolve_left hn
      have hu := (hNormalLoss i).2
      have hm := min_le_right hi ((room i).upper 0)
      dsimp [wholeFingerExpansion] at hu
      push_cast at hh hu
      omega
    have hContactLower : (physical i).lower 0 = ambient.lower 0 → max lo ((room i).lower 0) = lo := by
      intro hc
      have hIn := G.inside i 0
      have hContains := G.contains i 0
      exact max_eq_left (by omega)
    have hContactUpper : (physical i).upper 0 = ambient.upper 0 → min hi ((room i).upper 0) = hi := by
      intro hc
      have hIn := G.inside i 0
      have hContains := G.contains i 0
      exact min_eq_left (by omega)
    obtain ⟨l, r, hl, hr, hBounds⟩ := exists_phaseRegularIntervalEnclosure lo hi
      (max lo ((room i).lower 0)) (min hi ((room i).upper 0)) mesh normalPeriod mesh.pos
      ⟨le_max_left _ _, by omega, min_le_left _ _⟩ hDepth
      (by
        by_cases hc : (physical i).lower 0 = ambient.lower 0
        · exact Or.inl (hContactLower hc)
        · exact Or.inr (by have hh := hLowerGap hc; omega))
      (by
        by_cases hc : (physical i).upper 0 = ambient.upper 0
        · exact Or.inl (hContactUpper hc)
        · exact Or.inr (by have hh := hUpperGap hc; omega))
      hPeriod (hHiPhase.trans hLoPhase.symm)
    obtain ⟨hAL, hLA, hBR, hRH, hW, hPL, hPU, hLP, hRP, hSL, hSU⟩ := hBounds
    exact ⟨l, r, hl, hr, hAL, hLA, hBR, hRH, hW, hPL, hPU,
      hLP.trans hLoPhase, hRP.trans hLoPhase,
      fun hn => hSL (hLowerGap hn), fun hn => hSU (hUpperGap hn)⟩
  choose lower upper hL hU hData using hLocal
  exact ⟨lower, upper, fun i => ⟨hL i, hU i, hData i⟩⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.RawWholeFingerGeometry.exists_coarse_normal_cuts_p2mProof_fcdda43c5c31 := @ContinuousRectangleTilings.RawWholeFingerGeometry.exists_coarse_normal_cuts_p2mProof_fcdda43c5c31
