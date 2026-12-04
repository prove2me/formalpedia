-- Prove2me | solution 1 for ContinuousRectangleTilings.nativeInnerEnclosure_atlasCuts_zero
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:03:58.877939+00:00
-- url     : https://prove2.me/submissions/8ff11cdc-89ba-4c5a-aea1-a44920d1b6f6

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Coarse readback for the inner native enclosure at its literal wall. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

/-- The actual near wall is copied when the guard contacts it. In the
interior both endpoint phases, including the guard-endpoint branch of
the rounding proof, belong to the common absolute coarse atlas. -/
theorem nativeInnerEnclosure_atlasCuts_zero_p2mProof_80b0b68bcb16
    (B G : HalfOpenLatticeBox 3) (a : Site 3) (s : Fin 3 → Bool)
    (lo hi : Site 3) (mesh fat : ℕ) (hFat : 0 < fat)
    (hG : G.IsNestedIn B)
    (hCut : ∀ j, IsCoarseAtlasCut B 0 mesh fat j (G.lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j (G.upper j))
    (hFar : ∀ j, if s j then B.lower j + (fat : ℤ) ≤ G.lower j else G.upper j + (fat : ℤ) ≤ B.upper j)
    (hWall : ∀ j, (if s j then G.upper j = B.upper j else G.lower j = B.lower j) →
      openCornerAmbientLo a s G j = 0)
    (hLo : ∀ j, lo j ≤ 0)
    (hWidth : ∀ j, (fat : ℤ) ≤ hi j - lo j)
    (hPhaseHigh : ∀ j, (mesh : ℤ) ∣ physicalChartCut a s j (hi j))
    (hPhaseLow : ∀ j, lo j = openCornerAmbientLo a s G j ∨ (mesh : ℤ) ∣ physicalChartCut a s j (lo j)) :
    let R := openCornerBox a s lo hi
    R.IsNestedIn G →
    ∀ j, IsCoarseAtlasCut B 0 mesh fat j (R.lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j (R.upper j) := by
  intro R hR j
  have hD : ∀ x : ℤ, (mesh : ℤ) ∣ x → Int.ModEq (mesh : ℤ) x ((0 : Site 3) j) := by
    intro x hx
    apply Int.modEq_iff_dvd.mpr
    simpa using hx.neg_right
  have hHi := hD _ (hPhaseHigh j)
  have hLo' := hLo j
  have hFat' := Int.natCast_pos.mpr hFat
  have hW : (fat : ℤ) ≤ R.upper j - R.lower j := by
    rw [show R.upper j - R.lower j = hi j - lo j from openCornerBox_width a s lo hi j]
    exact hWidth j
  have hR' := hR j
  have hG' := hG j
  have hF := hFar j
  have hNear := hWall j
  have hPL := hPhaseLow j
  have hOuter := hCut j
  cases hs : s j
  · simp only [hs, Bool.false_eq_true, if_false] at hF hNear
    have hRlo : R.lower j = a j + lo j := by simp [R, openCornerBox, hs]
    have hRhi : R.upper j = a j + hi j := by simp [R, openCornerBox, hs]
    have hFM : Int.ModEq (mesh : ℤ) (R.upper j) ((0 : Site 3) j) := by
      simpa only [physicalChartCut, hs, Bool.false_eq_true, if_false, hRhi] using hHi
    refine ⟨?_, Or.inr (Or.inr ⟨hFM, by omega, by omega⟩)⟩
    by_cases hWall' : G.lower j = B.lower j
    · have he := hNear hWall'
      simp only [openCornerAmbientLo, hs, Bool.false_eq_true, if_false] at he
      exact Or.inl (by omega)
    · rcases hOuter.1 with he | he | hreg
      · exact (hWall' he).elim
      · omega
      · have hMod : Int.ModEq (mesh : ℤ) (R.lower j) ((0 : Site 3) j) := by
          rcases hPL with he | he
          · simp only [openCornerAmbientLo, hs, Bool.false_eq_true, if_false] at he
            have h : R.lower j = G.lower j := by omega
            exact h ▸ hreg.1
          · simpa only [physicalChartCut, hs, Bool.false_eq_true, if_false, hRlo] using hD _ he
        exact Or.inr (Or.inr ⟨hMod, by omega, by omega⟩)
  · simp only [hs, if_true] at hF hNear
    have hRlo : R.lower j = a j - hi j := by simp [R, openCornerBox, hs]
    have hRhi : R.upper j = a j - lo j := by simp [R, openCornerBox, hs]
    have hFM : Int.ModEq (mesh : ℤ) (R.lower j) ((0 : Site 3) j) := by
      simpa only [physicalChartCut, hs, if_true, hRlo] using hHi
    refine ⟨Or.inr (Or.inr ⟨hFM, by omega, by omega⟩), ?_⟩
    by_cases hWall' : G.upper j = B.upper j
    · have he := hNear hWall'
      simp only [openCornerAmbientLo, hs, if_true] at he
      exact Or.inr (Or.inl (by omega))
    · rcases hOuter.2 with he | he | hreg
      · omega
      · exact (hWall' he).elim
      · have hMod : Int.ModEq (mesh : ℤ) (R.upper j) ((0 : Site 3) j) := by
          rcases hPL with he | he
          · simp only [openCornerAmbientLo, hs, if_true] at he
            have h : R.upper j = G.upper j := by omega
            exact h ▸ hreg.1
          · simpa only [physicalChartCut, hs, if_true, hRhi] using hD _ he
        exact Or.inr (Or.inr ⟨hMod, by omega, by omega⟩)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.nativeInnerEnclosure_atlasCuts_zero_p2mProof_80b0b68bcb16 := @ContinuousRectangleTilings.nativeInnerEnclosure_atlasCuts_zero_p2mProof_80b0b68bcb16
