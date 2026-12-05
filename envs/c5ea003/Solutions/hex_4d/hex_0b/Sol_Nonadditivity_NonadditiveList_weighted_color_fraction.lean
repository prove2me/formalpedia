-- Prove2me | solution 1 for Nonadditivity.NonadditiveList.weighted_color_fraction
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:27:37.255132+00:00
-- url     : https://prove2.me/submissions/567afb5f-e7bd-46cc-8466-dd493769eb66

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_15.hex_60.Def_CapacityGap_CurrentWeightedProbability
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_e8.hex_6a.Thm_Nonadditivity_ListRecovery_corrected_fraction
import Theorems.hex_c4.hex_cf.Thm_Nonadditivity_ListRecovery_fraction_preimage
import Theorems.hex_41.hex_4b.Thm_Nonadditivity_ListRecovery_independent_words
import Theorems.hex_76.hex_d2.Thm_Nonadditivity_NonadditiveList_heavy_fraction
import Theorems.hex_b9.hex_8b.Thm_Nonadditivity_NonadditiveList_rounded_exists
import Theorems.hex_d3.hex_6b.Thm_Nonadditivity_SchurRectangle_corrected_eq

/-! List recovery for the uniform linear rectangle appearing after Schur
complementation of an alternating form. All counts are finite. -/
noncomputable section
namespace Nonadditivity.ListRecovery

open Finset

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
variable [Fintype V]





omit [Fintype V] [Fintype K] in
private theorem eval_surjective {Y : Type*} [AddCommGroup Y] [Module K Y] {k : ℕ}
    {x : Fin k → V} (h : LinearIndependent K x) :
    Function.Surjective (Nonadditivity.ListRecovery.eval (K := K) (Y := Y) x) := by
  intro y
  let B := Module.Basis.span h
  obtain ⟨A, hA⟩ := (B.constr K y).exists_extend
  refine ⟨A, funext fun i => ?_⟩
  have hh := LinearMap.congr_fun hA (B i)
  rw [B.constr_basis K] at hh
  simpa [Nonadditivity.ListRecovery.eval, B] using hh



omit [Fintype V] [Fintype K] in
/-- The images of any independent input tuple under a uniform linear map
are independent uniform output words. -/
theorem independent_images {Y : Type*} [AddCommGroup Y] [Module K Y]
    [Fintype Y] [DecidableEq Y] [Fintype (V →ₗ[K] Y)] {k : ℕ}
    (x : Fin k → V) (hx : LinearIndependent K x) (E : Finset Y) :
    ((univ.filter (fun A : V →ₗ[K] Y => ∀ j, A (x j) ∈ E)).card : ℝ) /
      Fintype.card (V →ₗ[K] Y) = ((E.card:ℝ) / Fintype.card Y) ^ k := by
  classical
  have h := fraction_preimage (Nonadditivity.ListRecovery.eval (K := K) (Y := Y) x) (eval_surjective hx) (Fintype.piFinset (fun _ : Fin k => E))
  simpa [Nonadditivity.ListRecovery.eval, Fintype.card_piFinset, div_pow] using h











section Alternating

open RandomForm
variable {I Q B : Type*} [LinearOrder I] [Fintype I] [Fintype Q] [DecidableEq Q]
  [Fintype B] [DecidableEq B]











end Alternating














end Nonadditivity.ListRecovery

end

/-! An explicit principal Schur complement, indexed by independent upper entries. -/
noncomputable section
namespace Nonadditivity.SchurRectangle

open Finset ListRecovery RandomForm ChartCore

variable {K ι R A S : Type*} [Field K] [LinearOrder ι] [Fintype ι]
  [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

















/-- The broadcast correction in the four-color scheme evaluates to the
full Schur complement of the realized form on those same three sets. -/
theorem scheme_correct {m : ℕ} (a : Fin m → Fin 4) (J : UpperPairs (Fin m) → K) :
    correctedRectangle (scheme K a).row (scheme K a).col (scheme K a).disjoint (scheme K a).correction J =
    schur (Nonadditivity.SchurRectangle.enumerate a 2) (Nonadditivity.SchurRectangle.enumerate a 1) (Nonadditivity.SchurRectangle.enumerate a 0) J :=
  corrected_eq _ _ _ _ (Nonadditivity.SchurRectangle.enumerate_apart a (by decide)) (Nonadditivity.SchurRectangle.enumerate_apart a (by decide)) _





end Nonadditivity.SchurRectangle

end

/-! A finite net for all row distributions. The spare symbol records unused
integer mass, so a rounded row is a multiset of size p on p+1 symbols. -/
noncomputable section
namespace Nonadditivity.NonadditiveList
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]



theorem rounded_card (p : ℕ) [Fact p.Prime] : Fintype.card (RoundedRow p) ≤ 2^(2*p) := by
  change Fintype.card (Sym (Option (ZMod p)) p) ≤ _
  rw [Sym.card_sym_eq_choose, Fintype.card_option, ZMod.card,
    show p+1+p-1 = 2*p by omega]
  exact Nat.choose_le_two_pow _ _











theorem heavy_contains {q : ℕ} {ν : Fin q → ZMod p → ℝ} {s : Fin q → RoundedRow p}
    (lo : ∀ i y, 0 ≤ ν i y) (dom : ∀ i y, ν i y ≤ 2*roundedWeight (s i) y)
    (y : Fin q → ZMod p) (hit : (2*(p:ℝ)^(-0.93:ℝ))^q ≤ ∏ i, ν i (y i)) :
    y ∈ heavyAnswers s := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have weights := Finset.prod_le_prod (s:=univ) (fun i _ => lo i (y i)) (fun i _ => dom i (y i))
  rw [Finset.prod_mul_distrib] at weights
  simp only [prod_const,card_univ,Fintype.card_fin] at weights
  rw [mul_pow] at hit
  exact (mul_le_mul_iff_of_pos_left (pow_pos (by norm_num : (0:ℝ)<2) q)).mp (hit.trans weights)





end Nonadditivity.NonadditiveList

end

/-! Every conditional law and every Schur core are quantified inside the
event for a single sampled alternating form. -/
noncomputable section
namespace Nonadditivity.NonadditiveList
open Finset SchurRectangle RandomForm Filter Topology
open scoped Classical



private theorem bad_maps_bound (p b q k : ℕ) [Fact p.Prime]
    [Fintype ((Fin b → ZMod p) →ₗ[ZMod p] (Fin q → ZMod p))] :
    ((Nonadditivity.NonadditiveList.badMaps p b q k).card:ℝ) / Fintype.card ((Fin b → ZMod p) →ₗ[ZMod p] (Fin q → ZMod p))
      ≤ ((2:ℝ)^(2*p))^q * ((p:ℝ)^b)^k * ((((p:ℝ)^(-0.93:ℝ)*p)^q)⁻¹)^k := by
  classical
  let V := Fin b → ZMod p
  let M := V →ₗ[ZMod p] (Fin q → ZMod p)
  let P := (Fin q → RoundedRow p) × (Fin k → V)
  let U (z : P) : Finset M := if LinearIndependent (ZMod p) z.2 then
    univ.filter (fun A : M => ∀ j, A (z.2 j) ∈ heavyAnswers z.1) else ∅
  let T : ℝ := (((p:ℝ)^(-0.93:ℝ)*p)^q)⁻¹
  have cover : Nonadditivity.NonadditiveList.badMaps p b q k ⊆ univ.biUnion U := by
    intro A hA
    have fail := (mem_filter.mp hA).2
    unfold WeightedRecovers at fail
    push Not at fail
    obtain ⟨ν,lo,mass,many⟩ := fail
    choose s dom using fun i => rounded_exists (ν i) (lo i) (mass i)
    conv at many => lhs; rw [← ZMod.card p]
    obtain ⟨x,ind,heavy⟩ := ListRecovery.independent_words (K:=ZMod p) _ k many
    apply mem_biUnion.mpr
    refine ⟨(s,x),mem_univ _,?_⟩
    simp only [U,ind,↓reduceIte,mem_filter,mem_univ,true_and]
    exact fun j => heavy_contains lo dom (A (x j)) ((mem_filter.mp (heavy j)).2)
  have tail (z : P) : ((U z).card:ℝ) / Fintype.card M ≤ T^k := by
    dsimp only [U]
    split_ifs with ind
    · rw [ListRecovery.independent_images z.2 ind (heavyAnswers z.1)]
      exact pow_le_pow_left₀ (by positivity) (heavy_fraction z.1) _
    · simp only [card_empty,Nat.cast_zero,zero_div]
      dsimp [T]; positivity
  have choices : (Fintype.card P:ℝ) ≤ ((2:ℝ)^(2*p))^q*((p:ℝ)^b)^k := by
    simp only [P,V,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      Nat.cast_mul,Nat.cast_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast rounded_card p
  calc
    _ ≤ ((∑ z : P, (U z).card : ℕ):ℝ) / Fintype.card M := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ = ∑ z : P, ((U z).card:ℝ) / Fintype.card M := by rw [Nat.cast_sum,sum_div]
    _ ≤ ∑ _z : P, T^k := sum_le_sum fun z _ => tail z
    _ = (Fintype.card P:ℝ)*T^k := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right choices (by dsimp [T]; positivity)

private theorem weighted_exponent {p b q k m : ℕ}
    (hp : 0 < (p:ℝ)) (big : 336 ≤ Real.log (p:ℝ))
    (rows : 0.47*(m:ℝ) ≤ q) (cols : (b:ℝ)*Real.log p ≤ 7.515*m)
    (rank : 200*(p:ℝ) ≤ (k:ℝ)*Real.log p) :
    ((2:ℝ)^(2*p))^q * ((p:ℝ)^b)^k * ((((p:ℝ)^(-0.93:ℝ)*p)^q)⁻¹)^k ≤
      Real.exp (-(p:ℝ)*m/8) := by
  have colq : (b:ℝ)*Real.log p ≤ 16*q := by linarith only [rows,cols,Nat.cast_nonneg (α:=ℝ) m]
  have defect : 0.02*((q:ℝ)*Real.log p) ≤ 0.07*((q:ℝ)*Real.log p)-b*Real.log p := by
    linarith only [colq,mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α:=ℝ) q),
      Nat.cast_nonneg (α:=ℝ) q]
  have final : (q:ℝ)*(2*p)*Real.log 2 + k*(b*Real.log (p:ℝ)) -
      k*(0.07*((q:ℝ)*Real.log p)) ≤ -(p:ℝ)*m/8 := by
    have G := mul_le_mul_of_nonneg_left defect (Nat.cast_nonneg (α:=ℝ) k)
    have H := mul_le_mul_of_nonneg_right rank (Nat.cast_nonneg (α:=ℝ) q)
    have V := mul_le_mul_of_nonneg_right rows hp.le
    have L := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (show 0 ≤ (q:ℝ)*p by positivity)
    nlinarith only [G,H,V,L,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hp.le]
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_exp]
  repeat first | rw [Real.log_mul (by positivity) (by positivity)] | rw [Real.log_pow] |
    rw [Real.log_inv] | rw [Real.log_rpow hp]
  push_cast
  linarith only [final]







end Nonadditivity.NonadditiveList

end

/-! Every conditional law and every Schur core are quantified inside the
event for a single sampled alternating form. -/

open Nonadditivity
open Nonadditivity.NonadditiveList
open Finset SchurRectangle RandomForm Filter Topology
open scoped Classical

theorem solution {p m : ℕ} [Fact p.Prime] (a : Fin m → Fin 4)
    (big : 336 ≤ Real.log (p:ℝ)) (rows : 0.47*(m:ℝ) ≤ (positions a 2).card)
    (cols : ((positions a 1).card:ℝ)*Real.log p ≤ 7.515*m) :
    ((univ.filter fun J : UpperPairs (Fin m) → ZMod p =>
      ¬ WeightedRecovers (fun i x => (residual J (positions a 2) (positions a 1)
        (positions a 0)).toLin' x i) p (weightedWordCutoff p)).card:ℝ) /
      Fintype.card (UpperPairs (Fin m) → ZMod p) ≤ Real.exp (-(p:ℝ)*m/8) := by
  classical
  let K := ZMod p
  let X := scheme K a
  let V := Fin X.added → K
  letI : Fintype (V →ₗ[K] (Fin X.queries → K)) :=
    Fintype.ofEquiv (Matrix (Fin X.queries) (Fin X.added) K) Matrix.toLin'.toEquiv
  let E := Nonadditivity.NonadditiveList.badMaps p X.added X.queries (weightedRankCutoff p)
  have corrected (J : UpperPairs (Fin m) → ZMod p) :
      ListRecovery.correctedRectangle X.row X.col X.disjoint X.correction J =
        residual J (positions a 2) (positions a 1) (positions a 0) := scheme_correct a J
  have equal : (univ.filter fun J : UpperPairs (Fin m) → ZMod p =>
      ¬ WeightedRecovers (fun i x => (residual J (positions a 2) (positions a 1)
        (positions a 0)).toLin' x i) p (weightedWordCutoff p)) =
      univ.filter fun J => (ListRecovery.correctedRectangle X.row X.col X.disjoint X.correction J).toLin' ∈ E := by
    ext J
    simp only [mem_filter,mem_univ,true_and,E,Nonadditivity.NonadditiveList.badMaps,corrected,weightedWordCutoff]
    rfl
  rw [equal,ListRecovery.corrected_fraction]
  apply (bad_maps_bound p X.added X.queries (weightedRankCutoff p)).trans
  apply weighted_exponent (by exact_mod_cast (Fact.out : p.Prime).pos) big rows cols
  exact (div_le_iff₀ (by linarith : 0 < Real.log (p:ℝ))).mp (Nat.le_ceil _)
