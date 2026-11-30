-- Prove2me | solution 1 for Wikipedia.SzemeredisTheorem.SmoothSieveCutoff.integral_pairedEnvelope_mul_unrestrictedPrimeSupportTerm_eq_zero_of_prime_gt
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-14T11:56:41.06617+00:00
-- url     : https://prove2.me/submissions/3383fa40-d5d5-4b5c-8156-bb87499c7047

/- Mechanically transplanted from https://github.com/plby/lean-proofs.git at 8822f7ddef30fadbd92e1c6ab4ed897af356af5e. Original scopes and proof bytes are oracle-derived. -/
import Definitions.hex_0d.hex_77.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Geometry
import Definitions.hex_15.hex_81.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Independence
import Definitions.hex_0c.hex_66.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_ReducedResidues
import Definitions.hex_d9.hex_85.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_WTrick
import Definitions.hex_59.hex_b1.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalCarryCellDiscrepancy
import Definitions.hex_4e.hex_c5.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalCarryCellPartition
import Definitions.hex_77.hex_1c.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalCarryEulerBridge
import Definitions.hex_da.hex_53.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalDivisorExpansion
import Definitions.hex_e8.hex_b4.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalDivisorIntegralCancellation
import Definitions.hex_2d.hex_b4.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalDivisorRankinTruncation
import Definitions.hex_9f.hex_0f.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalDivisorTruncation
import Definitions.hex_34.hex_36.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalEulerCompletion
import Definitions.hex_89.hex_6b.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryBlockBoundary
import Definitions.hex_d7.hex_35.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryBlockEulerBridge
import Definitions.hex_b9.hex_50.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryDivisorExpansion
import Definitions.hex_7b.hex_a1.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryEulerTail
import Definitions.hex_3f.hex_5d.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryFourierBridge
import Definitions.hex_71.hex_ac.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryFourierTailBound
import Definitions.hex_67.hex_2a.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryFourierTailPolylog
import Definitions.hex_89.hex_b3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryHarmonicLcmEulerBound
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
import Definitions.hex_dc.hex_8d.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_PrimeHarmonicProductBound
import Definitions.hex_22.hex_31.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoff
import Definitions.hex_5e.hex_8f.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourier
import Definitions.hex_eb.hex_e3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourierProductTail
import Definitions.hex_15.hex_54.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourierTail
import Definitions.hex_62.hex_2c.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothMajorant
import Definitions.hex_e8.hex_21.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_TruncatedDivisorSum
import Definitions.hex_ea.hex_be.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_UnrestrictedPrimeSupportEulerSeries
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Theorems.hex_61.hex_68.Thm_Wikipedia_SzemeredisTheorem_SmoothSieveCutoff_smoothDivisorFamilyCoefficient_eq_zero_of_not_mem
import Theorems.hex_70.hex_b1.Thm_Wikipedia_SzemeredisTheorem_fixedFamilyPairedPrimeStateDivisorFamily_not_mem_of_prime_gt
import Theorems.hex_30.hex_10.Thm_Wikipedia_SzemeredisTheorem_fixedFamilyPrimeSupportEulerTerm_eq_coefficient_mul_density
import Theorems.hex_de.hex_e0.Thm_Wikipedia_SzemeredisTheorem_integrable_pairedCutoffFourierEnvelope_mul_fixedFamilyPrimeSupportCoefficient
import Theorems.hex_57.hex_8d.Thm_Wikipedia_SzemeredisTheorem_integral_pairedCutoffFourierEnvelope_mul_fixedFamilyPrimeSupportCoefficient_eq_sum_states
import Theorems.hex_90.hex_6a.Thm_Wikipedia_SzemeredisTheorem_unrestrictedPrimeSupportTerm_eq_sum_nonemptyAssignments

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

section


/-!
# Full-space cancellation of the canonical divisor truncation error

Fourier inversion sees the unrestricted primewise divisor expansion as a
finite sum over squarefree paired divisor families.  Terms whose left or
right divisor has crossed the coordinatewise cutoff have zero full-space
integral, because the smooth cutoff is supported in `(-∞, 1)`.  Thus the
unrestricted integral is exactly the coordinatewise-truncated integral.
-/

namespace Wikipedia.SzemeredisTheorem

open MeasureTheory
open scoped ArithmeticFunction.Moebius BigOperators

namespace SmoothSieveCutoff





end SmoothSieveCutoff

/-! ## The three paired states at every active prime/form incidence -/













/-! ## The squarefree divisor family encoded by a state assignment -/



















































theorem fixedFamilyPairedPrimeStateDivisorFamily_pos
    {κ : Type*} [Fintype κ]
    {P : Finset Nat.Primes}
    (support : FixedFamilyPrimeSupportAssignment κ P)
    (A : FixedFamilyPairedPrimeStateAssignment support)
    (q : κ) :
    0 <
        (fixedFamilyPairedPrimeStateDivisorFamily support A q).1 ∧
      0 <
        (fixedFamilyPairedPrimeStateDivisorFamily support A q).2 := by
  classical
  unfold fixedFamilyPairedPrimeStateDivisorFamily
  constructor <;>
    exact Finset.prod_pos fun p _hp => p.1.prop.pos













/-! ## Fourier integration of one support fiber -/

















end Wikipedia.SzemeredisTheorem

end

section





/-!
# Complete Euler series for the canonical carry model

The canonical divisor expansion naturally produces a finite Euler product
over the primes at most the Selberg radius.  This file defines the honest
complete prime-support series, identifies it with the existing paired
Fourier Euler product, and compares its Fourier integral with the finite
prime-support expression.

There are two logically separate convergence statements.

* At each fixed Fourier frequency the support series is absolutely
  convergent.  In the selected CFZ primorial regime this follows from the
  exact integer coefficient geometry proved below.
* After multiplication by the paired Schwartz envelope, the series is
  absolutely summable in `L¹`.  This is what permits termwise Fourier
  inversion.  It is stronger than pointwise absolute convergence and is
  proved explicitly below rather than inferred from a pointwise `tsum`.
-/

namespace Wikipedia.SzemeredisTheorem

open Filter MeasureTheory Topology
open scoped BigOperators

/-! ## Integer coefficient geometry of canonical carry vectors -/





/-! ## The honest complete support series and Euler integrand -/













/-! ## Expanding one active prime support into nonempty form supports -/



theorem mem_fixedFamilyNonemptyPrimeSupportAssignmentChoices
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Finset Nat.Primes}
    {support : FixedFamilyPrimeSupportAssignment κ P} :
    support ∈ fixedFamilyNonemptyPrimeSupportAssignmentChoices κ P ↔
      ∀ p, (support p).Nonempty := by
  classical
  simp [fixedFamilyNonemptyPrimeSupportAssignmentChoices,
    Finset.nonempty_iff_ne_empty]







/-! ## A large active prime is killed by full-space Fourier inversion -/





/-! ## A summable uniform majorant and `L¹` convergence -/





















/-! ## The completion tail as one absolutely convergent series -/





















/-! ## Exact remaining interface for diagonal growing-box decay -/

















end Wikipedia.SzemeredisTheorem

end
/-!
# Complete Euler series for the canonical carry model

The canonical divisor expansion naturally produces a finite Euler product
over the primes at most the Selberg radius.  This file defines the honest
complete prime-support series, identifies it with the existing paired
Fourier Euler product, and compares its Fourier integral with the finite
prime-support expression.

There are two logically separate convergence statements.

* At each fixed Fourier frequency the support series is absolutely
  convergent.  In the selected CFZ primorial regime this follows from the
  exact integer coefficient geometry proved below.
* After multiplication by the paired Schwartz envelope, the series is
  absolutely summable in `L¹`.  This is what permits termwise Fourier
  inversion.  It is stronger than pointwise absolute convergence and is
  proved explicitly below rather than inferred from a pointwise `tsum`.
-/
open Wikipedia.SzemeredisTheorem
open Filter MeasureTheory Topology
open scoped BigOperators
/-! ## Integer coefficient geometry of canonical carry vectors -/
/-! ## The honest complete support series and Euler integrand -/
/-! ## Expanding one active prime support into nonempty form supports -/
/-! ## A large active prime is killed by full-space Fourier inversion -/

open Wikipedia.SzemeredisTheorem.SmoothSieveCutoff in
/-- Full-space integral of one complete-series support term vanishes as
soon as its active prime set contains a prime above `R`. -/
theorem
    solution
    {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (χ : SmoothSieveCutoff)
    {R : ℕ} (hR : 1 < R)
    (forms : κ → AffineForm ι ℤ)
    (P : Finset Nat.Primes)
    (p : {p // p ∈ P}) (hpR : R < (p : ℕ)) :
    (∫ tu : (κ → ℝ) × (κ → ℝ),
        pairedCutoffFourierEnvelope χ tu.1 tu.2 *
          unrestrictedPrimeSupportTerm
            (pairedFourierPrimeLocalFactor
              R forms tu.1 tu.2) P
        ∂(volume.prod volume)) = 0 := by
  classical
  rw [show
      (fun tu : (κ → ℝ) × (κ → ℝ) =>
        pairedCutoffFourierEnvelope χ tu.1 tu.2 *
          unrestrictedPrimeSupportTerm
            (pairedFourierPrimeLocalFactor
              R forms tu.1 tu.2) P) =
        fun tu =>
          ∑ support ∈
              fixedFamilyNonemptyPrimeSupportAssignmentChoices κ P,
            pairedCutoffFourierEnvelope χ tu.1 tu.2 *
              fixedFamilyPrimeSupportEulerTerm
                R forms P tu.1 tu.2 support by
      funext tu
      rw [unrestrictedPrimeSupportTerm_eq_sum_nonemptyAssignments,
        Finset.mul_sum]]
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro support hsupport
    have hpSupport : (support p).Nonempty :=
      (mem_fixedFamilyNonemptyPrimeSupportAssignmentChoices.mp
        hsupport) p
    calc
      (∫ tu : (κ → ℝ) × (κ → ℝ),
          pairedCutoffFourierEnvelope χ tu.1 tu.2 *
            fixedFamilyPrimeSupportEulerTerm
              R forms P tu.1 tu.2 support
          ∂(volume.prod volume)) =
          ∫ tu : (κ → ℝ) × (κ → ℝ),
            (pairedCutoffFourierEnvelope χ tu.1 tu.2 *
              fixedFamilyPrimeSupportCoefficient
                R tu.1 tu.2 support) *
              fixedFamilyPrimeSupportDensity forms support
            ∂(volume.prod volume) := by
        apply integral_congr_ae
        exact ae_of_all _ fun tu => by
          dsimp only
          rw [fixedFamilyPrimeSupportEulerTerm_eq_coefficient_mul_density
            R forms P tu.1 tu.2 support]
          ring
      _ =
          (∑ A : FixedFamilyPairedPrimeStateAssignment support,
              (smoothDivisorFamilyCoefficient χ.toFun R
                (fixedFamilyPairedPrimeStateDivisorFamily
                  support A) : ℂ)) *
            fixedFamilyPrimeSupportDensity forms support := by
        rw [integral_mul_const,
          integral_pairedCutoffFourierEnvelope_mul_fixedFamilyPrimeSupportCoefficient_eq_sum_states]
      _ = 0 := by
        apply mul_eq_zero_of_left
        apply Finset.sum_eq_zero
        intro A _hA
        exact_mod_cast
          χ.smoothDivisorFamilyCoefficient_eq_zero_of_not_mem
            hR
            (fixedFamilyPairedPrimeStateDivisorFamily support A)
            (fixedFamilyPairedPrimeStateDivisorFamily_pos support A)
            (fixedFamilyPairedPrimeStateDivisorFamily_not_mem_of_prime_gt
              support A p hpSupport hpR)
  · intro support _hsupport
    have h :=
      (integrable_pairedCutoffFourierEnvelope_mul_fixedFamilyPrimeSupportCoefficient
        χ R support).mul_const
          (fixedFamilyPrimeSupportDensity forms support)
    apply h.congr
    exact ae_of_all _ fun tu => by
      dsimp only
      rw [fixedFamilyPrimeSupportEulerTerm_eq_coefficient_mul_density
        R forms P tu.1 tu.2 support]
      ring
