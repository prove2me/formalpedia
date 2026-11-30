-- Prove2me | Theorems.hex_f9.hex_3a.Thm_Zeta23_RvM_backlund_horizontal_of_count_at
-- name    : Zeta23.RvM.backlund_horizontal_of_count_at
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-08-17T21:38:22.138973+00:00
-- url     : https://prove2.me/theorems/f93a2811-23e0-4dba-8ad4-90a27e38edf5
-- title:
--   Backlund's horizontal bound, parametric form: $|\mathrm{Im}\int_{1/2}^2 \zeta'/\zeta| \le 2\pi(C+1)\log T$
-- statement:
--   **Setup.** For $T \in \mathbb{R}$ let $\mathrm{reZeroSet}(T) = \{\sigma \in [1/2, 2] : \mathrm{Re}\,\zeta(\sigma + iT) = 0\}$, and call $\rho$ a nontrivial zero of $\zeta$ if $\zeta(\rho) = 0$ and $0 < \mathrm{Re}\,\rho < 1$.
--
--   **Statement.** Fix real constants $C$ and $T_0$, and assume that for every $T \ge T_0$ the set $\mathrm{reZeroSet}(T)$ is finite with $\#\,\mathrm{reZeroSet}(T) \le C \log T$. Then for every $T \ge \max(T_0, 3)$ such that no nontrivial zero of $\zeta$ has ordinate $T$,
--
--   $$\Bigl|\,\mathrm{Im} \int_{1/2}^{2} \frac{\zeta'}{\zeta}(\sigma + iT)\, d\sigma\,\Bigr| \;\le\; 2\pi\,(C + 1)\,\log T,$$
--
--   with the fully explicit constant $2\pi(C+1)$.
--
--   **Role.** The quantitative core of Backlund's bound in `Zeta23.RvM.Backlund`: it follows from the interval-splitting induction `Zeta23.RvM.im_integral_logDeriv_le_aux` (each subinterval free of zeros of $\mathrm{Re}\,\zeta$ contributes at most $2\pi$ to the argument variation). Its consumer `Zeta23.RvM.backlund_horizontal_of_count` repackages it in existential form for the Riemann–von Mangoldt theorem.
-- source:
--   https://github.com/anthropics/zeta-23-lean/blob/182afbf851aa42a8ae78507be83f2356d3a33260/Zeta23/RvM/Backlund.lean#L296-L316

import Batteries.Tactic.Lemma
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Data.Real.StarOrdered
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombinationPrime
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Definitions.hex_d0.hex_86.Def_Zeta23_Defs
import Definitions.hex_0d.hex_26.Def_Zeta23_Hypotheses
import Definitions.hex_5c.hex_51.Def_Zeta23_RvM_BacklundDefs
import Definitions.hex_16.hex_8c.Def_Zeta23_Statement

open Complex Set MeasureTheory Real intervalIntegral
attribute [-instance] LieAlgebra.ofAssociativeAlgebra
open Zeta23
open RvM

theorem Zeta23.RvM.backlund_horizontal_of_count_at {C T₀ : ℝ}
    (hJ : ∀ T : ℝ, T₀ ≤ T →
      (reZeroSet T).Finite ∧ ((reZeroSet T).ncard : ℝ) ≤ C * Real.log T) :
    ∀ T : ℝ, max T₀ 3 ≤ T →
    (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) →
    |(∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (σ + T * I)).im|
      ≤ 2 * Real.pi * (C + 1) * Real.log T := by sorry
