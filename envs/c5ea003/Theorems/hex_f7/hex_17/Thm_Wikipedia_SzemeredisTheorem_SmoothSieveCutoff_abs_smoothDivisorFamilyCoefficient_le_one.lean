-- Prove2me | Theorems.hex_f7.hex_17.Thm_Wikipedia_SzemeredisTheorem_SmoothSieveCutoff_abs_smoothDivisorFamilyCoefficient_le_one
-- name    : Wikipedia.SzemeredisTheorem.SmoothSieveCutoff.abs_smoothDivisorFamilyCoefficient_le_one
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-14T09:34:57.43343+00:00
-- url     : https://prove2.me/theorems/f7176e98-fe0c-4e98-ad59-b5988ec9028e
-- title:
--   Smooth divisor-family coefficients have absolute value at most one
-- statement:
--   For every smooth sieve cutoff $\chi$, natural cutoff parameter $R$, finite index type $\kappa$, and paired divisor family $z:\kappa\to\mathbb N\times\mathbb N$, the smooth divisor-family coefficient satisfies $|c_{\chi,R}(z)|\le1$.
-- source:
--   https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/Wikipedia/GreenTao/Sieve/DivisorCoefficientBounds.lean#L53-L75

/- Mechanically transplanted from https://github.com/plby/lean-proofs.git at 8822f7ddef30fadbd92e1c6ab4ed897af356af5e. Original scopes and proof bytes are oracle-derived. -/
import Definitions.hex_0d.hex_77.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Geometry
import Definitions.hex_15.hex_81.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Independence
import Definitions.hex_0c.hex_66.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_ReducedResidues
import Definitions.hex_d9.hex_85.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_WTrick
import Definitions.hex_fc.hex_a3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CongruenceAverage
import Definitions.hex_7e.hex_05.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ExceptionalPrimes
import Definitions.hex_ac.hex_b3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_LinearFormsExpansion
import Definitions.hex_eb.hex_37.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_LocalFactors
import Definitions.hex_22.hex_31.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoff
import Definitions.hex_62.hex_2c.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothMajorant
import Definitions.hex_e8.hex_21.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_TruncatedDivisorSum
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
/-!
# Uniform bounds for finite smooth-divisor expansions

The finite Selberg expansion contains two smooth Möbius-cutoff coefficients
for every form.  This file records the elementary bounds needed to propagate
a uniform arithmetic-density error through that expansion.

For a `SmoothSieveCutoff`, every cutoff value lies in `[0,1]` and the
Möbius function has absolute value at most one.  Hence each divisor summand
and each product-family coefficient has absolute value at most one.

The choice set is also counted exactly.  There are `R` positive choices in
`[1,R]`, two choices per form, and therefore

`card (smoothDivisorFamilyChoices κ R) = R ^ (2 * card κ)`.

The final theorems combine these facts with the triangle inequality.  A
uniform density perturbation of size `ε` changes the divisor sum by at most
`R ^ (2 * card κ) * ε`; a second theorem retains exactly the two scalar
prefactors occurring in the normalized Selberg expansion.
-/
open Wikipedia.SzemeredisTheorem
open scoped ArithmeticFunction.Moebius BigOperators
open Wikipedia.SzemeredisTheorem.SmoothSieveCutoff
/-! ## Coefficient bounds -/

theorem Wikipedia.SzemeredisTheorem.SmoothSieveCutoff.abs_smoothDivisorFamilyCoefficient_le_one
    {κ : Type*} [Fintype κ]
    (χ : SmoothSieveCutoff) (R : ℕ)
    (z : κ → ℕ × ℕ) :
    |smoothDivisorFamilyCoefficient χ.toFun R z| ≤ 1 := by sorry
