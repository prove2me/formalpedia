-- Prove2me | solution 1 for Wikipedia.SzemeredisTheorem.norm_pairedFourierPrimeLocalFactor_sub_one_le_rpow_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-14T11:53:30.102878+00:00
-- url     : https://prove2.me/submissions/982661ff-14a4-4e87-ba3d-9504da3f4917

/- Mechanically transplanted from https://github.com/plby/lean-proofs.git at 8822f7ddef30fadbd92e1c6ab4ed897af356af5e. Original scopes and proof bytes are oracle-derived. -/
import Definitions.hex_0d.hex_77.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Geometry
import Definitions.hex_15.hex_81.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Independence
import Definitions.hex_0c.hex_66.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_ReducedResidues
import Definitions.hex_d9.hex_85.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_WTrick
import Definitions.hex_89.hex_6b.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryBlockBoundary
import Definitions.hex_d7.hex_35.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryBlockEulerBridge
import Definitions.hex_b9.hex_50.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryDivisorExpansion
import Definitions.hex_7b.hex_a1.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryEulerTail
import Definitions.hex_3f.hex_5d.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryFourierBridge
import Definitions.hex_dc.hex_9f.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCongruenceBoundary
import Definitions.hex_18.hex_b7.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ComplexEulerProductComparison
import Definitions.hex_9c.hex_73.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ComplexLocalFactorControl
import Definitions.hex_7b.hex_70.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ComplexZetaModelComparison
import Definitions.hex_fc.hex_a3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CongruenceAverage
import Definitions.hex_2d.hex_a4.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CyclicMajorant
import Definitions.hex_7e.hex_05.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ExceptionalPrimes
import Definitions.hex_e8.hex_8b.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_FourierZetaParameters
import Definitions.hex_6a.hex_e0.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_GoodPrimeAffineRank
import Definitions.hex_db.hex_90.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_GoodPrimeLocalFactorBound
import Definitions.hex_ac.hex_b3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_LinearFormsExpansion
import Definitions.hex_eb.hex_37.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_LocalFactors
import Definitions.hex_71.hex_74.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_MultivariateFourierExpansion
import Definitions.hex_9b.hex_56.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_PairedDivisibilityCRT
import Definitions.hex_da.hex_05.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_PairedLocalFactors
import Definitions.hex_22.hex_31.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoff
import Definitions.hex_5e.hex_8f.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourier
import Definitions.hex_eb.hex_e3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourierProductTail
import Definitions.hex_15.hex_54.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourierTail
import Definitions.hex_62.hex_2c.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothMajorant
import Definitions.hex_e8.hex_21.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_TruncatedDivisorSum
import Definitions.hex_ea.hex_be.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_UnrestrictedPrimeSupportEulerSeries
import Definitions.hex_7e.hex_1b.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_WTrickedGoodPrime
import Definitions.hex_c2.hex_60.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_WTrickedLocalFactors
import Definitions.hex_f9.hex_75.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ZetaEulerProductIdentification
import Definitions.hex_7f.hex_76.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ZetaNearOne
import Definitions.hex_70.hex_1a.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Finite_Mean
import Definitions.hex_e0.hex_b5.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_LinearForms_Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic
import Theorems.hex_9a.hex_f6.Thm_Wikipedia_SzemeredisTheorem_norm_pairedFourierFirstOrderLocalModel_sub_one_le
import Theorems.hex_08.hex_ea.Thm_Wikipedia_SzemeredisTheorem_norm_pairedFourierLocalFactor_sub_firstOrder_le

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
/-!
# Unrestricted finite-prime-support Euler series

An Euler product is not the pointwise factorization of the divisor sum in
which every divisor is separately truncated by `d ≤ R`.  This file records
the honest unrestricted object that has such a factorization.

For a prime-indexed family `L p`, put

`E S = ∏ p ∈ S, (L p - 1)`

for a finite set of active primes `S`.  If the local errors are absolutely
summable, then the series over all finite prime supports is absolutely
summable and

`∑' S, E S = ∏' p, L p`.

Thus the unrestricted squarefree prime-support expansion has a rigorous
Euler product, with no divisor cutoff and no conditional rearrangement.
The final section specializes the construction to the exact paired Fourier
local factors.  Comparing this unrestricted series with the original
coordinatewise truncation remains a separate approximation theorem.
-/
open Wikipedia.SzemeredisTheorem
open scoped BigOperators
/-! ## Generic absolutely convergent support expansion -/
/-! ## Absolute convergence of paired-Fourier local errors -/

open Wikipedia.SzemeredisTheorem in
/-- At every good prime, the complete paired Fourier local error is
dominated by a summable first-order power plus the familiar square error.
-/
theorem solution
    {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    {forms : κ → AffineForm ι ℤ}
    (hnonzero : NonzeroCoefficientVectors forms)
    (hindependent : PairwiseIndependentCoefficients forms)
    {R : ℕ} (hR : 2 ≤ R)
    (t u : κ → ℝ) (p : Nat.Primes)
    (hlarge : exceptionalPrimeBound forms < (p : ℕ)) :
    ‖pairedFourierPrimeLocalFactor
          R forms t u p - 1‖ ≤
      (3 * Fintype.card κ : ℝ) *
          (p : ℝ) ^
            (-(Real.log (R : ℝ))⁻¹ - 1) +
        (4 : ℝ) ^ Fintype.card κ /
          (p : ℝ) ^ 2 := by
  let : NeZero (p : ℕ) := ⟨p.prop.ne_zero⟩
  let firstOrder : ℂ :=
    pairedFourierFirstOrderLocalModel
      R (p : ℕ) t u
  have hremainder :
      ‖pairedFourierPrimeLocalFactor
            R forms t u p - firstOrder‖ ≤
        (4 : ℝ) ^ Fintype.card κ /
          (p : ℝ) ^ 2 := by
    simpa only [pairedFourierPrimeLocalFactor, firstOrder] using
      norm_pairedFourierLocalFactor_sub_firstOrder_le
        hnonzero hindependent hR p.prop hlarge t u
  have hfirst :
      ‖firstOrder - 1‖ ≤
        (3 * Fintype.card κ : ℝ) *
          (p : ℝ) ^
            (-(Real.log (R : ℝ))⁻¹ - 1) := by
    simpa only [firstOrder] using
      norm_pairedFourierFirstOrderLocalModel_sub_one_le
        hR p t u
  calc
    ‖pairedFourierPrimeLocalFactor
          R forms t u p - 1‖ ≤
        ‖pairedFourierPrimeLocalFactor
            R forms t u p - firstOrder‖ +
          ‖firstOrder - 1‖ := by
      have hrewrite :
          pairedFourierPrimeLocalFactor
              R forms t u p - 1 =
            (pairedFourierPrimeLocalFactor
                R forms t u p - firstOrder) +
              (firstOrder - 1) := by
        ring
      rw [hrewrite]
      exact norm_add_le _ _
    _ ≤
        (4 : ℝ) ^ Fintype.card κ /
            (p : ℝ) ^ 2 +
          (3 * Fintype.card κ : ℝ) *
            (p : ℝ) ^
              (-(Real.log (R : ℝ))⁻¹ - 1) :=
      add_le_add hremainder hfirst
    _ = _ := by ring
