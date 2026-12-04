-- Prove2me | solution 1 for ContinuousRectangleTilings.PreselectedTransverseLanes.exists_capWithFixedParkingBank_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:20:13.433571+00:00
-- url     : https://prove2.me/submissions/11983b9c-ae3f-4e9f-8f66-b8653609e749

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_b2.hex_00.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_appendCapLookahead_four

/-! Every dormant parking address is filled positively in the cap.
Such envelopes emit no sources, leaving the exact original omission. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
noncomputable section

namespace ContinuousRectangleTilings.PreselectedTransverseLanes

open scoped Classical

theorem exists_capWithFixedParkingBank_four_p2mProof_b2abd880b2cf {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ,
    ∀ {ι τ κ : Type} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
      {I : Finset ι} {F : ι → HalfOpenLatticeBox 3} {start : ℤ} {height pad coarse : ℕ}
      {radius space : ℤ} (X : MixedCapCollars P M movie A I F start height pad coarse radius space)
      {mesh : ℕ+} {phase : Site 3} {keys : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
      {side gap margin : ℕ} (L : PreselectedTransverseLanes mesh phase A keys J O side gap margin),
    let bank := keys.product (Finset.univ : Finset (Fin 3))
    let large := max cutoff (max pad coarse)
    cutoff ≤ height → 0 ≤ space →
    large ≤ side → 2 * space ≤ (side : ℤ) →
    (∀ j, (large : ℤ) ≤ A.upper j - A.lower j ∧ 2 * space ≤ A.upper j - A.lower j) →
    (M : ℕ) ∣ side → 0 < margin → 4 * coarse ≤ margin → 6 * coarse + 1 ≤ gap →
    (∀ p ∈ I, ∀ q ∈ bank, (X.outer p).SeparatedBy (L.box q) (6 * (coarse : ℤ) + 1)) →
    ∃ emptyHole : τ × Fin 3 → HalfOpenLatticeBox 3,
    ∃ Y : MixedCapCollars P M movie A (I.disjSum bank) (Sum.elim F emptyHole) start height pad coarse radius space,
      (I.disjSum bank).biUnion (fun p => ((Sum.elim F emptyHole) p).finsetCells) =
        I.biUnion (fun p => (F p).finsetCells) ∧
      (∀ p, Y.outer (.inl p) = X.outer p) ∧
      (∀ q, Y.outer (.inr q) = L.box q) ∧
      (∀ q (hq : q ∈ bank), (Y.collars ⟨.inr q, Finset.inr_mem_disjSum.mpr hq⟩).count = 0) ∧
      (∀ q : ↥I, (Y.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = (X.collars q).count) ∧
      (∀ q ∈ bank, (emptyHole q).finsetCells = ∅) := by
  obtain ⟨cutoff, attach⟩ := hP.exists_appendCapLookahead_four M hM
  refine ⟨cutoff, ?_⟩
  intro ι τ κ movie A I F start height pad coarse radius space X mesh phase keys J O side gap margin L
    bank large hHeight hSpace hSide hSideSpace hBase hPeriod hMargin hWall hGap hApart
  have hKey (p : τ × Fin 3) (hp : p ∈ bank) : p.1 ∈ keys := (Finset.mem_product.mp hp).1
  have hWidth (p : τ × Fin 3) (hp : p ∈ bank) (j : Fin 3) :
      (large : ℤ) ≤ (L.box p).upper j - (L.box p).lower j ∧
        2 * space ≤ (L.box p).upper j - (L.box p).lower j := by
    by_cases hj : j = p.2
    · subst j
      rw [L.normal_lower _ (hKey p hp), L.normal_upper _ (hKey p hp)]
      exact hBase p.2
    · rw [L.transverse_width _ (hKey p hp) _ hj]
      exact ⟨Int.ofNat_le.mpr hSide, hSideSpace⟩
  have hSpan (p : τ × Fin 3) (hp : p ∈ bank) :
      ProjectedRodExterior.NonspanningTwo A (L.box p) := by
    let i := p.2.succAbove (0 : Fin 2)
    let j := p.2.succAbove (1 : Fin 2)
    have hPositive (k : Fin 3) (hk : k ≠ p.2) : A.lower k < (L.box p).lower k := by
      have hh := (L.transverse_margin p (hKey p hp) k hk).1
      have hm := Int.natCast_pos.mpr hMargin
      omega
    exact ⟨i, j, fun he => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective he),
      Or.inl (hPositive i (Fin.succAbove_ne _ _)), Or.inl (hPositive j (Fin.succAbove_ne _ _))⟩
  apply attach X bank L.box hHeight hSpace (fun p hp => L.nested p (hKey p hp)) _ _ hSpan _ _ _ hApart
  · intro p hp j
    exact ⟨(Int.ofNat_le.mpr (le_max_left cutoff (max pad coarse))).trans (hWidth p hp j).1,
      (hWidth p hp j).2,
      (Int.ofNat_le.mpr (le_max_right cutoff (max pad coarse))).trans (hWidth p hp j).1⟩
  · intro p hp
    let i := p.2.succAbove (0 : Fin 2)
    let j := p.2.succAbove (1 : Fin 2)
    refine ⟨i, j, fun he => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective he), ?_, ?_⟩
    · rw [L.transverse_width p (hKey p hp) i (Fin.succAbove_ne _ _)]
      exact Int.natCast_dvd_natCast.mpr hPeriod
    · rw [L.transverse_width p (hKey p hp) j (Fin.succAbove_ne _ _)]
      exact Int.natCast_dvd_natCast.mpr hPeriod
  · intro p hp j
    by_cases hj : j = p.2
    · subst j
      exact Or.inl (L.normal_lower p (hKey p hp))
    · have hh := (L.transverse_margin p (hKey p hp) j hj).1
      have hm : 4 * (coarse : ℤ) ≤ margin := by exact_mod_cast hWall
      exact Or.inr (by omega)
  · intro p hp j
    by_cases hj : j = p.2
    · subst j
      exact Or.inl (L.normal_upper p (hKey p hp))
    · have hh := (L.transverse_margin p (hKey p hp) j hj).2
      have hm : 4 * (coarse : ℤ) ≤ margin := by exact_mod_cast hWall
      exact Or.inr (by omega)
  · intro p hp q hq hne
    exact (L.separated hp hq hne).lower_gap (by exact_mod_cast hGap)

end ContinuousRectangleTilings.PreselectedTransverseLanes

end

theorem solution : type_of% @ContinuousRectangleTilings.PreselectedTransverseLanes.exists_capWithFixedParkingBank_four_p2mProof_b2abd880b2cf := @ContinuousRectangleTilings.PreselectedTransverseLanes.exists_capWithFixedParkingBank_four_p2mProof_b2abd880b2cf
