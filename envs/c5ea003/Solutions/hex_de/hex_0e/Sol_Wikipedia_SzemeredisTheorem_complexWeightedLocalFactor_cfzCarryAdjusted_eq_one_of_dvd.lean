-- Prove2me | solution 1 for Wikipedia.SzemeredisTheorem.complexWeightedLocalFactor_cfzCarryAdjusted_eq_one_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-14T10:50:13.790608+00:00
-- url     : https://prove2.me/submissions/dfe2366b-18c4-4636-9a09-8bee00b6b287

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
import Definitions.hex_6e.hex_49.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_WTrickedEulerCorrection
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
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic
import Theorems.hex_c9.hex_3c.Thm_Wikipedia_SzemeredisTheorem_cfzCarryAdjustedAffineForm_zeroFinsetZMod_eq_empty

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

section



/-!
# Geometry of integer affine-form systems

The Goldston--Yıldırım estimate is stated for finite systems of integer
affine forms with nonzero, pairwise non-proportional coefficient vectors and
uniformly bounded coefficients.  This file packages those hypotheses and
verifies them for the Conlon--Fox--Zhao progression forms.
-/

namespace Wikipedia.SzemeredisTheorem

namespace AffineForm





end AffineForm











@[simp]
theorem cfzAffineForm_constant {k : ℕ} (q : CFZFormIndex k) :
    (cfzAffineForm q).constant = 0 :=
  rfl

@[simp]
theorem cfzAffineForm_coefficient {k : ℕ}
    (q : CFZFormIndex k) :
    (cfzAffineForm q).coefficient = cfzCoefficient q :=
  rfl









end Wikipedia.SzemeredisTheorem

end

section




/-!
# Small-prime local factors for W-tricked affine forms

If `ψ` is an integer affine form, the affine form occurring after the
`W`-trick is

`x ↦ W * ψ(x) + b`.

At a prime `p ∣ W` this form is identically `b` modulo `p`.  When `b` is a
reduced residue modulo `W`, it is therefore nowhere zero modulo `p`.  This
makes every small-prime avoidance factor, including the complex factor
produced by paired Fourier inversion, exactly one.
-/

namespace Wikipedia.SzemeredisTheorem

open scoped BigOperators



@[simp]
theorem wTrickedAffineForm_constant {ι : Type*}
    (W b : ℕ) (ψ : AffineForm ι ℤ) :
    (wTrickedAffineForm W b ψ).constant =
      (W : ℤ) * ψ.constant + b :=
  rfl

@[simp]
theorem wTrickedAffineForm_coefficient {ι : Type*}
    (W b : ℕ) (ψ : AffineForm ι ℤ) (i : ι) :
    (wTrickedAffineForm W b ψ).coefficient i =
      (W : ℤ) * ψ.coefficient i :=
  rfl



























end Wikipedia.SzemeredisTheorem

end

section



/-!
# Exact small/large-prime factorization on CFZ carry blocks

The carry constants introduced by quotient-block decomposition do not
disturb the W-trick at primes dividing `W`: every carry-adjusted affine form
is still the constant reduced residue `b` modulo such a prime.  This file
upgrades that observation from real avoidance products to the complex
Fourier local factors.

For a packaged selected carry block we consequently identify the product of
the arithmetic/zeta ratios at `p ≤ w` with the already normalized
`smallPrimeZetaCorrection`.  The complementary product is exactly the
bounded-mask product from `CFZCarryEulerTail`.  Once `w` contains the
fixed `k`-exceptional range, the direct `O_k(p⁻²)` estimate proves
multipliability on the complement and yields an exact small/large split of
the complete arithmetic correction.
-/

namespace Wikipedia.SzemeredisTheorem

open scoped BigOperators

/-! ## Unit complex factors at primes dividing the primorial -/

/-- Every complex-weighted avoidance product of carry-adjusted CFZ forms is
pointwise one at a prime dividing `W`. -/
theorem
    complexWeightedLocalAvoidanceProduct_cfzCarryAdjusted_eq_one_of_dvd
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {k p : ℕ} [NeZero p]
    (N W b : ℕ)
    (hp : p.Prime) (hpW : p ∣ W) (hWb : W.Coprime b)
    (forms : κ → CFZFormIndex k) (c : κ → ℤ)
    (a : κ → ℂ) (x : CFZVariable k → ZMod p) :
    complexWeightedLocalAvoidanceProduct p
        (fun q =>
          cfzCarryAdjustedAffineForm
            N W b (forms q) (c q))
        a x = 1 := by
  simp [complexWeightedLocalAvoidanceProduct,
    cfzCarryAdjustedAffineForm_zeroFinsetZMod_eq_empty
      N W b hp hpW hWb]





/-! ## Exact small-prime correction for a packaged carry block -/







/-! ## The complementary product and the exact complete correction -/









end Wikipedia.SzemeredisTheorem

end
/-!
# Exact small/large-prime factorization on CFZ carry blocks

The carry constants introduced by quotient-block decomposition do not
disturb the W-trick at primes dividing `W`: every carry-adjusted affine form
is still the constant reduced residue `b` modulo such a prime.  This file
upgrades that observation from real avoidance products to the complex
Fourier local factors.

For a packaged selected carry block we consequently identify the product of
the arithmetic/zeta ratios at `p ≤ w` with the already normalized
`smallPrimeZetaCorrection`.  The complementary product is exactly the
bounded-mask product from `CFZCarryEulerTail`.  Once `w` contains the
fixed `k`-exceptional range, the direct `O_k(p⁻²)` estimate proves
multipliability on the complement and yields an exact small/large split of
the complete arithmetic correction.
-/
open Wikipedia.SzemeredisTheorem
open scoped BigOperators
/-! ## Unit complex factors at primes dividing the primorial -/

open Wikipedia.SzemeredisTheorem in
/-- The averaged complex local factor of a carry-adjusted CFZ family is one
at a prime dividing `W`. -/
theorem solution
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {k p : ℕ} [NeZero p]
    (N W b : ℕ)
    (hp : p.Prime) (hpW : p ∣ W) (hWb : W.Coprime b)
    (forms : κ → CFZFormIndex k) (c : κ → ℤ)
    (a : κ → ℂ) :
    complexWeightedLocalFactor p
        (fun q =>
          cfzCarryAdjustedAffineForm
            N W b (forms q) (c q))
        a = 1 := by
  unfold complexWeightedLocalFactor
  rw [show
      complexWeightedLocalAvoidanceProduct p
          (fun q =>
            cfzCarryAdjustedAffineForm
              N W b (forms q) (c q))
          a =
        fun _x => 1 by
      funext x
      exact
        complexWeightedLocalAvoidanceProduct_cfzCarryAdjusted_eq_one_of_dvd
          N W b hp hpW hWb forms c a x]
  exact Fintype.expect_one
