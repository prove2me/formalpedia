-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_paddedWideNativeLandingFamily
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:45:03.045498+00:00
-- url     : https://prove2.me/submissions/5248fa0c-38e2-4aa8-9025-b0b9f1c2a7d2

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
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_76.hex_d4.Thm_ContinuousRectangleTilings_exists_wideNativeFixedApertureBentExitFamily

/-! Jointly select private far columns after fixed-width native F/G exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton







theorem horizontal_eq_normal_or_turn {i : Fin 3} (hi : i ≠ 2) {j : Fin 3} (hj : j ≠ 2) :
    j = i ∨ j = openCornerTurnAxis i := by
  fin_cases i <;> fin_cases j <;> simp_all [openCornerTurnAxis]







namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T fat minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T fat minSpan turnMargin extra F f L s axis cut)





end FixedApertureBentExit



end ContinuousRectangleTilings

end

/-! Actual width and reach budgets when both legs of the native path are widened. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



/-- Separated late phases and the full oriented inequalities needed
for a wide landing. The bent cut includes the wing itself, and the
physical padded hull pays for both the shifted cut and the turn. -/
theorem exists_paddedWideNativeLandingFamily_p2mProof_84bad37aec6e {I : Type} [Fintype I]
    (banned : Fin 3 → Finset ℤ) (T pad fat extra enlargement tagBound banBound : ℕ)
    (F : I → HalfOpenLatticeBox 3) (f L : I → Fin 3 → ℕ) (s : I → Fin 3 → Bool)
    (axis : I → Fin 3) (hT : 0 < T) (hI : Fintype.card I ≤ tagBound)
    (hBan : ∀ j, (banned j).card ≤ banBound) (hAxis : ∀ t, axis t ≠ 2)
    (hFit : ∀ t j, 14 * T + 3 * pad ≤ f t j)
    (hNest : ∀ t j, f t j ≤ L t j)
    (hExtra : paddedWideLandingBudget T enlargement fat tagBound banBound ≤ extra) :
    let wing := wideNativeGridWing T enlargement
    let cut (t : I) := ((openCornerReach (f t) (L t) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
    let J := Fin ((banBound + Fintype.card I + 1) * (8 * enlargement + 1) + Fintype.card I)
    ∃ (X : ∀ t, FixedApertureBentExit J banned T pad (wing + fat) fat extra
      (F t) (f t) (L t) (s t) (axis t) (cut t)) (coarse : I → Site 3),
      (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧
        (X t).far j ∉ banned j) ∧
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) ∧
      (∀ t, cut t + ((X t).turn : ℤ) + 3 * (T : ℤ) ≤
        (openCornerReach (f t) (L t) (openCornerTurnAxis (axis t)) : ℤ) + extra) ∧
      ∀ t j, j ≠ (2 : Fin 3) →
        let r := (openCornerReach (f t) (L t) j : ℤ)
        let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
        r + (fat : ℤ) + wing ≤ z + (T : ℤ) ∧
          z + 2 * (T : ℤ) + wing + fat ≤ r + extra := by
  intro wing cut J
  have he (t : I) (j : Fin 3) (_ : j ≠ axis t) :
      openCornerNativeOffset T pad (axis t) j + 7 * T + pad ≤ f t j := by
    have hh := hFit t j
    unfold openCornerNativeOffset
    split <;> omega
  have hR (t : I) (j : Fin 3) : f t j ≤ openCornerReach (f t) (L t) j := by
    fin_cases j
    · exact hNest t 0
    · exact Nat.le_add_left _ _
    · exact hNest t 2
  have hCut (t : I) : (f t (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t := by
    exact Int.ofNat_le.mpr ((hR t _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hSearch : banBound + Fintype.card I + 1 ≤ banBound + tagBound + 1 := by omega
  have hB : wing + fat + (banBound + Fintype.card I + 1) * (4 * wideNativeGridScale T enlargement) + 3 * T ≤ extra :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hSearch) _) _).trans
      ((le_max_left _ _).trans hExtra)
  obtain ⟨X, coarse, hPhase, hDist⟩ := exists_wideNativeFixedApertureBentExitFamily
    banned T pad (wing + fat) fat extra enlargement banBound F f L s axis cut hT hBan hAxis he hCut hB
  let labelSpace := (banBound + tagBound + 1) * (8 * enlargement + 1) + tagBound
  let travel := (banBound + labelSpace + 1) * (4 * T)
  have hCards : Fintype.card J ≤ labelSpace := by
    change Fintype.card (Fin ((banBound + Fintype.card I + 1) * (8 * enlargement + 1) + Fintype.card I)) ≤ _
    rw [Fintype.card_fin]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hSearch) hI
  have hTravel (j : Fin 3) : ((banned j).card + Fintype.card J + 1) * (4 * T) ≤ travel :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add (hBan j) hCards) _)
  have hSpan (t : I) : (X t).native.span < wing + fat + travel :=
    (X t).span_lt.trans_le (Nat.add_le_add_left (hTravel (axis t)) (wing + fat))
  have hTurn (t : I) : (X t).turn < fat + travel :=
    (X t).turn_lt.trans_le (Nat.add_le_add_left (hTravel (openCornerTurnAxis (axis t))) _)
  have hRoom : 3 * (wing + fat) + travel + 3 * T ≤ extra := (le_max_right _ _).trans hExtra
  have hRoomZ : 3 * ((wing : ℤ) + fat) + (travel : ℤ) + 3 * (T : ℤ) ≤ extra := by exact_mod_cast hRoom
  have hTurnZ (t : I) : ((X t).turn : ℤ) < (fat : ℤ) + travel := by exact_mod_cast hTurn t
  refine ⟨X, coarse, hPhase, hDist, ?_, ?_⟩
  · intro t
    simp only [cut, Nat.cast_add]
    have h := hTurnZ t
    omega
  · intro t j hj r z
    rcases horizontal_eq_normal_or_turn (hAxis t) hj with he | he
    · subst j
      have hTlo : ((wing : ℤ) + fat) ≤ ((X t).native.span : ℤ) := by exact_mod_cast (X t).native.span_min
      have hThi : ((X t).native.span : ℤ) < (wing : ℤ) + fat + travel := by exact_mod_cast hSpan t
      simp only [z, if_true]
      constructor <;> omega
    · subst j
      have h := hTurnZ t
      dsimp only [z, r]
      rw [if_neg (openCornerTurnAxis_ne _)]
      simp only [cut, Nat.cast_add]
      constructor <;> omega

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_paddedWideNativeLandingFamily_p2mProof_84bad37aec6e := @ContinuousRectangleTilings.exists_paddedWideNativeLandingFamily_p2mProof_84bad37aec6e
