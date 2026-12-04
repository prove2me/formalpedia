-- Prove2me | solution 1 for ContinuousRectangleTilings.DirectionalHoleAdmissible.exists_baseRun_split_with_normal_buffer
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T05:01:50.972692+00:00
-- url     : https://prove2.me/submissions/38ecd617-2609-4aab-9d09-9c82f9cf8285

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
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_24.hex_e1.Thm_ContinuousRectangleTilings_DirectionalHoleAdmissible_exists_fullSpan_baseRun_split

/-! Use the same period-correct split when bounded padding near two
opposite walls could otherwise make one continuing carrier span both. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.DirectionalHoleAdmissible

theorem exists_baseRun_split_with_normal_buffer_p2mProof_cba65baa6502
    {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4} (hn : normal ≠ movie)
    {M g0 bound gap buffer : ℕ}
    (hM : 0 < M) (hb : 0 < buffer)
    (H : DirectionalHoleAdmissible A B movie M g0 bound gap (.baseRun normal hn))
    (hSpace : 2 * (max g0 buffer : ℤ) + (M : ℤ) ≤ B.upper normal - B.lower normal) :
    ∃ cut : ℤ, let left := B.axisSlab normal (B.lower normal) cut
      let right := B.axisSlab normal cut (B.upper normal)
      cut ≡ B.lower normal [ZMOD (M : ℤ)] ∧
      (buffer : ℤ) ≤ B.upper normal - cut ∧ (buffer : ℤ) ≤ cut - B.lower normal ∧
      DirectionalHoleAdmissible A left movie M g0 bound gap (.baseRun normal hn) ∧
      DirectionalHoleAdmissible A right movie M g0 bound gap (.baseRun normal hn) ∧
      Disjoint left.finsetCells right.finsetCells ∧
      left.finsetCells ∪ right.finsetCells = B.finsetCells := by
  let D := A.axisSlab normal (B.lower normal) (B.upper normal)
  have hDN (i : Fin 4) (hi : i ≠ normal) : D.lower i = A.lower i ∧ D.upper i = A.upper i := by
    simp [D, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hi]
  have hD : D.lower normal = B.lower normal ∧ D.upper normal = B.upper normal := by
    simp [D, HalfOpenLatticeBox.axisSlab]
  have hDA : D.IsNestedIn A := by
    intro i
    by_cases hi : i = normal
    · subst i
      rw [hD.1, hD.2]
      exact H.nested normal
    · rw [(hDN i hi).1, (hDN i hi).2]
      exact ⟨le_rfl, (H.nested i).1.trans ((H.nested i).2.1.trans (H.nested i).2.2), le_rfl⟩
  have hLocal : DirectionalHoleAdmissible D B movie M g0 bound gap (.baseRun normal hn) := by
    refine ⟨?_, H.minimum_width, H.side_condition, ?_⟩
    · intro i
      by_cases hi : i = normal
      · subst i
        rw [hD.1, hD.2]
        exact ⟨le_rfl, (H.nested normal).2.1, le_rfl⟩
      · simpa only [(hDN i hi).1, (hDN i hi).2] using H.nested i
    · intro i
      by_cases hi : i = normal
      · subst i
        exact ⟨Or.inl hD.1.symm, Or.inl hD.2.symm⟩
      · simpa only [(hDN i hi).1, (hDN i hi).2] using H.boundary_gaps i
  obtain ⟨cut, hPhase, hCutUpper, hCutLower, hLeft, hRight, hDisjoint, hUnion⟩ :=
    hLocal.exists_fullSpan_baseRun_split hn hM hb hD.1.symm hD.2.symm hSpace
  rw [hD.2] at hCutUpper
  rw [hD.1] at hCutLower
  let L := B.axisSlab normal (B.lower normal) cut
  let R := B.axisSlab normal cut (B.upper normal)
  have hL0 : L.lower normal = B.lower normal ∧ L.upper normal = cut := by
    simp [L, HalfOpenLatticeBox.axisSlab]
  have hR0 : R.lower normal = cut ∧ R.upper normal = B.upper normal := by
    simp [R, HalfOpenLatticeBox.axisSlab]
  change DirectionalHoleAdmissible D L movie M g0 bound gap (.baseRun normal hn) at hLeft
  change DirectionalHoleAdmissible D R movie M g0 bound gap (.baseRun normal hn) at hRight
  have hNest (X : HalfOpenLatticeBox 4) (hX : X.IsNestedIn D) : X.IsNestedIn A :=
    fun i => ⟨(hDA i).1.trans (hX i).1, (hX i).2.1, (hX i).2.2.trans (hDA i).2.2⟩
  refine ⟨cut, hPhase, hCutUpper, hCutLower,
    ⟨hNest L hLeft.nested, hLeft.minimum_width, hLeft.side_condition, ?_⟩,
    ⟨hNest R hRight.nested, hRight.minimum_width, hRight.side_condition, ?_⟩,
    hDisjoint, hUnion⟩
  · intro i
    by_cases hi : i = normal
    · subst i
      have hWidth : (g0 : ℤ) ≤ B.upper normal - cut := by
        simpa only [hR0.1, hR0.2] using hRight.minimum_width normal
      rw [hL0.1, hL0.2]
      refine ⟨(H.boundary_gaps normal).1, Or.inr ?_⟩
      have hh : (DirectionalHoleKind.baseRun normal hn).requiredGap g0 gap normal = g0 := by
        simp [DirectionalHoleKind.requiredGap, hn]
      rw [hh]
      have hu := (H.nested normal).2.2
      omega
    · simpa only [(hDN i hi).1, (hDN i hi).2] using hLeft.boundary_gaps i
  · intro i
    by_cases hi : i = normal
    · subst i
      have hWidth : (g0 : ℤ) ≤ cut - B.lower normal := by
        simpa only [hL0.1, hL0.2] using hLeft.minimum_width normal
      rw [hR0.1, hR0.2]
      refine ⟨Or.inr ?_, (H.boundary_gaps normal).2⟩
      have hh : (DirectionalHoleKind.baseRun normal hn).requiredGap g0 gap normal = g0 := by
        simp [DirectionalHoleKind.requiredGap, hn]
      rw [hh]
      have hl := (H.nested normal).1
      omega
    · simpa only [(hDN i hi).1, (hDN i hi).2] using hRight.boundary_gaps i

end ContinuousRectangleTilings.DirectionalHoleAdmissible

theorem solution : type_of% @ContinuousRectangleTilings.DirectionalHoleAdmissible.exists_baseRun_split_with_normal_buffer_p2mProof_cba65baa6502 := @ContinuousRectangleTilings.DirectionalHoleAdmissible.exists_baseRun_split_with_normal_buffer_p2mProof_cba65baa6502
