-- Prove2me | solution 1 for ContinuousRectangleTilings.DirectionalHoleAdmissible.exists_fullSpan_baseRun_split
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T05:00:53.130526+00:00
-- url     : https://prove2.me/submissions/bfcec153-0548-46d1-b95c-2f5d2ad6fb4c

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
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Split a full-span base run before applying any positive local tiling. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

namespace DirectionalHoleAdmissible

/-- Both halves of the original full-span run are still admissible in the
original ambient. They keep their shared physical face and their original
normal residue. Distinct original runs still require their original
separation, while the two halves share only this prescribed cut. -/
theorem exists_fullSpan_baseRun_split_p2mProof_63d79807dcfb
    {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4} (hn : normal ≠ movie)
    {M g0 bound gap buffer : ℕ}
    (hM : 0 < M) (hb : 0 < buffer)
    (H : DirectionalHoleAdmissible A B movie M g0 bound gap (.baseRun normal hn))
    (hLo : B.lower normal = A.lower normal) (hHi : B.upper normal = A.upper normal)
    (hSpace : 2 * (max g0 buffer : ℤ) + (M : ℤ) ≤ B.upper normal - B.lower normal) :
    ∃ cut : ℤ, let left := B.axisSlab normal (B.lower normal) cut
      let right := B.axisSlab normal cut (B.upper normal)
      cut ≡ B.lower normal [ZMOD (M : ℤ)] ∧
      (buffer : ℤ) ≤ A.upper normal - cut ∧ (buffer : ℤ) ≤ cut - A.lower normal ∧
      DirectionalHoleAdmissible A left movie M g0 bound gap (.baseRun normal hn) ∧
      DirectionalHoleAdmissible A right movie M g0 bound gap (.baseRun normal hn) ∧
      Disjoint left.finsetCells right.finsetCells ∧
      left.finsetCells ∪ right.finsetCells = B.finsetCells := by
  let m := max g0 buffer
  let a := B.lower normal
  let b := B.upper normal
  have hG : (g0 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
  have hB : (buffer : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
  have hm : (0 : ℤ) < (m : ℤ) := (Int.natCast_pos.mpr hb).trans_le hB
  have hWide : 2 * (m : ℤ) + (M : ℤ) ≤ b - a := by simpa only [m, Nat.cast_max, a, b] using hSpace
  obtain ⟨z, hzLo, hzHi, hRes, _⟩ :=
    exists_residueCorrect_avoiding_endpoints ∅ 0 M 0 (a + (m : ℤ)) a (by simp) hM
  simp only [endpointAvoidanceWidth, Nat.zero_mul, add_zero] at hzHi
  have hZa : (m : ℤ) ≤ z - a := by omega
  have hBz : (m : ℤ) ≤ b - z := by omega
  have hAz : a ≤ z := by omega
  have hZb : z ≤ b := by omega
  have hAL : a = A.lower normal := hLo
  have hBU : b = A.upper normal := hHi
  have hAP : (M : ℤ) ∣ z - a := Int.modEq_iff_dvd.mp hRes.symm
  have hBP : (M : ℤ) ∣ b - a := H.side_condition.1
  have hZP : (M : ℤ) ∣ b - z := by
    have h := dvd_sub hBP hAP
    convert h using 1
    ring
  let L := B.axisSlab normal a z
  let R := B.axisSlab normal z b
  have hLR (j : Fin 4) (hj : j ≠ normal) :
      L.lower j = B.lower j ∧ L.upper j = B.upper j ∧
      R.lower j = B.lower j ∧ R.upper j = B.upper j := by
    simp [L, R, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  have hN : L.lower normal = a ∧ L.upper normal = z ∧
      R.lower normal = z ∧ R.upper normal = b := by
    simp [L, R, HalfOpenLatticeBox.axisSlab]
  have hL : DirectionalHoleAdmissible A L movie M g0 bound gap (.baseRun normal hn) := by
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro j
      by_cases hj : j = normal
      · subst j
        rw [hN.1, hN.2.1, ← hAL, ← hBU]
        exact ⟨le_rfl, hAz, hZb⟩
      · simpa only [(hLR j hj).1, (hLR j hj).2.1] using H.nested j
    · intro j
      by_cases hj : j = normal
      · subst j
        rw [hN.1, hN.2.1]
        exact hG.trans hZa
      · simpa only [(hLR j hj).1, (hLR j hj).2.1] using H.minimum_width j
    · rw [hN.1, hN.2.1]
      exact hAP
    · intro j hj
      simpa only [(hLR j hj).1, (hLR j hj).2.1] using H.side_condition.2 j hj
    · intro j
      by_cases hj : j = normal
      · subst j
        rw [hN.1, hN.2.1, ← hAL, ← hBU]
        simp only [DirectionalHoleKind.requiredGap, if_neg hn]
        exact ⟨Or.inl True.intro, Or.inr (hG.trans hBz)⟩
      · simpa only [(hLR j hj).1, (hLR j hj).2.1] using H.boundary_gaps j
  have hR : DirectionalHoleAdmissible A R movie M g0 bound gap (.baseRun normal hn) := by
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro j
      by_cases hj : j = normal
      · subst j
        rw [hN.2.2.1, hN.2.2.2, ← hAL, ← hBU]
        exact ⟨hAz, hZb, le_rfl⟩
      · simpa only [(hLR j hj).2.2.1, (hLR j hj).2.2.2] using H.nested j
    · intro j
      by_cases hj : j = normal
      · subst j
        rw [hN.2.2.1, hN.2.2.2]
        exact hG.trans hBz
      · simpa only [(hLR j hj).2.2.1, (hLR j hj).2.2.2] using H.minimum_width j
    · rw [hN.2.2.1, hN.2.2.2]
      exact hZP
    · intro j hj
      simpa only [(hLR j hj).2.2.1, (hLR j hj).2.2.2] using H.side_condition.2 j hj
    · intro j
      by_cases hj : j = normal
      · subst j
        rw [hN.2.2.1, hN.2.2.2, ← hAL, ← hBU]
        simp only [DirectionalHoleKind.requiredGap, if_neg hn]
        exact ⟨Or.inr (hG.trans hZa), Or.inl True.intro⟩
      · simpa only [(hLR j hj).2.2.1, (hLR j hj).2.2.2] using H.boundary_gaps j
  refine ⟨z, hRes, hBU ▸ hB.trans hBz, hAL ▸ hB.trans hZa, hL, hR,
    B.axisSlab_finsetCells_disjoint normal a z b, ?_⟩
  have hUnion := B.axisSlab_finsetCells_split normal a z b hAz hZb
  have hWhole : B.axisSlab normal a b = B :=
    B.axisSlab_eq_self normal
  exact hUnion.trans (congrArg HalfOpenLatticeBox.finsetCells hWhole)

end DirectionalHoleAdmissible

end ContinuousRectangleTilings

theorem solution : type_of% @ContinuousRectangleTilings.DirectionalHoleAdmissible.exists_fullSpan_baseRun_split_p2mProof_63d79807dcfb := @ContinuousRectangleTilings.DirectionalHoleAdmissible.exists_fullSpan_baseRun_split_p2mProof_63d79807dcfb
