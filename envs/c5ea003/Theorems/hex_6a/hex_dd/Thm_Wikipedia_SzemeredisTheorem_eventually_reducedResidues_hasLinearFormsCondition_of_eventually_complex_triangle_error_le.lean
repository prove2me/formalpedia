-- Prove2me | Theorems.hex_6a.hex_dd.Thm_Wikipedia_SzemeredisTheorem_eventually_reducedResidues_hasLinearFormsCondition_of_eventually_complex_triangle_error_le
-- name    : Wikipedia.SzemeredisTheorem.eventually_reducedResidues_hasLinearFormsCondition_of_eventually_complex_triangle_error_le
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-14T09:54:16.632811+00:00
-- url     : https://prove2.me/theorems/6add9192-5c4b-4b2f-93d8-8950429e2a33
-- title:
--   Two eventual complex error bounds give a uniform linear-forms condition
-- statement:
--   Fix natural $k,W$, a family of real majorants $\nu_{M,b}$ on $\mathbb Z/(M+1)\mathbb Z$, and complex intermediate main terms for each Boolean CFZ exponent pattern. Suppose that for every reduced residue $b$ modulo $W$ and each pattern, eventually the complexified selected-product mean differs from the main term by at most $c$, and the main term differs from $1$ by at most $e$. Then eventually, simultaneously for all reduced residues, the $k$-linear-forms condition holds with error $c+e$.
-- source:
--   https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/Wikipedia/GreenTao/Sieve/ReducedResidueCyclicLinearFormsAssembly.lean#L67-L127

/- Mechanically transplanted from https://github.com/plby/lean-proofs.git at 8822f7ddef30fadbd92e1c6ab4ed897af356af5e. Original scopes and proof bytes are oracle-derived. -/
import Definitions.hex_bb.hex_d8.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Condition
import Definitions.hex_0d.hex_77.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Geometry
import Definitions.hex_15.hex_81.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Independence
import Definitions.hex_0c.hex_66.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_ReducedResidues
import Definitions.hex_d9.hex_85.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_WTrick
import Definitions.hex_fc.hex_a3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CongruenceAverage
import Definitions.hex_2d.hex_a4.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CyclicMajorant
import Definitions.hex_7e.hex_05.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ExceptionalPrimes
import Definitions.hex_e8.hex_8b.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_FourierZetaParameters
import Definitions.hex_ac.hex_b3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_LinearFormsExpansion
import Definitions.hex_eb.hex_37.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_LocalFactors
import Definitions.hex_71.hex_74.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_MultivariateFourierExpansion
import Definitions.hex_22.hex_31.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoff
import Definitions.hex_5e.hex_8f.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourier
import Definitions.hex_eb.hex_e3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourierProductTail
import Definitions.hex_15.hex_54.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourierTail
import Definitions.hex_62.hex_2c.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothMajorant
import Definitions.hex_e8.hex_21.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_TruncatedDivisorSum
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
/-!
# Reduced-residue cyclic linear-forms assembly

The analytic sieve estimates one fixed reduced residue and one fixed
Boolean-selected subproduct at a time.  Both indexing types are finite once
the `W`-trick modulus and the number of forms have been fixed.  This file
records the exact finite-intersection step needed by the final sieve:
eventual non-strict error bounds are retained unchanged, without passing
through a `Tendsto` statement and without requiring estimates for residues
that are not coprime to `W`.

The second theorem packages the triangle step used when the cyclic
subproduct mean is first compared with a complex Euler main term, and that
main term is then compared with one.
-/
open Wikipedia.SzemeredisTheorem
open Filter

theorem
    Wikipedia.SzemeredisTheorem.eventually_reducedResidues_hasLinearFormsCondition_of_eventually_complex_triangle_error_le
    {k W : ℕ}
    (ν : (M : ℕ) → ℕ → ZMod (M + 1) → ℝ)
    (mainTerm : ℕ → ℕ → LinearFormsExponent k → ℂ)
    {cyclicError mainTermError : ℝ}
    (hcyclic :
      ∀ b, b ∈ reducedResidues W →
        ∀ e : LinearFormsExponent k,
          ∀ᶠ M : ℕ in atTop,
            ‖(mean
                  (linearFormsProduct k (M + 1)
                    (ν M b) e) : ℂ) -
                mainTerm M b e‖ ≤ cyclicError)
    (hmainTerm :
      ∀ b, b ∈ reducedResidues W →
        ∀ e : LinearFormsExponent k,
          ∀ᶠ M : ℕ in atTop,
            ‖mainTerm M b e - 1‖ ≤ mainTermError) :
    ∀ᶠ M : ℕ in atTop,
      ∀ b, b ∈ reducedResidues W →
        HasLinearFormsCondition
          k (M + 1) (ν M b)
            (cyclicError + mainTermError) := by sorry
