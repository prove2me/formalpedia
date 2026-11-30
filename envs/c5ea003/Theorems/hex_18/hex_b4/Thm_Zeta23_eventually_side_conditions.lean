-- Prove2me | Theorems.hex_18.hex_b4.Thm_Zeta23_eventually_side_conditions
-- name    : Zeta23.eventually_side_conditions
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-08-17T21:56:29.723985+00:00
-- url     : https://prove2.me/theorems/18b435f9-5169-47ff-8491-c9cd457953be
-- title:
--   The four side conditions of the assembly hold eventually
-- statement:
--   Let $Z$ be an abstract zero configuration, $H$ the paper's input package `PaperInputs Z` (explicit formula H-EF, Riemann–von Mangoldt H-RvM, Montgomery–Vaughan, $\Gamma$-facts), and $P = (\varrho, \lambda, w)$ a valid parameter tuple, with $L = \lambda\, l(T)$, $l(T) = \log(T/2\pi)$. The theorem discharges, in one statement, the four "small" eventual hypotheses of the abstract assembly `Assembly.thmA_abstract`:
--
--   1. for all large $T$, the zero-side matrix equals the prime-side matrix, $G_Z(P,T) = G_p(T)$ (the H-EF bridge: [eq:Gdef]'s two expressions agree);
--   2. for all large $T$, the normalization constant $a = L^{-1}\int \varphi^2$ satisfies $1 - 2w/L \le a \le 1$;
--   3. there is a constant $C$ such that for all large $T$ the boundary zero count $N(I' \setminus I) = N(T - \sqrt{T},\, T) + N(2T,\, 2T + \sqrt{T})$ (Lean's `NII`) is at most $C \sqrt{T}\, l(T)$;
--   4. the error factor $\mathcal{E}_T = w/L + (l^2 + X)\log l/(T l) + T^{\lambda/2 - 1}$ (Lean's `P.calE`) tends to $0$ as $T \to \infty$.
--
--   The proofs come from `Taper.lean` (taper estimates for $a$), the H-EF bridge in `GzGp.lean`, Tail's boundary count via H-RvM's local count, and Assembly's $\mathcal{E}_T \to 0$. Located in `Zeta23.Main`, it is consumed by `Zeta23.thmA_lam_of_traces`.
-- source:
--   https://github.com/anthropics/zeta-23-lean/blob/182afbf851aa42a8ae78507be83f2356d3a33260/Zeta23/Main.lean#L141-L160

import Mathlib
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_e8.hex_f5.Def_Zeta23_Assembly
import Definitions.hex_aa.hex_c3.Def_Zeta23_Assembly_Inputs
import Definitions.hex_d0.hex_86.Def_Zeta23_Defs
import Definitions.hex_65.hex_07.Def_Zeta23_Defs_Profile
import Definitions.hex_62.hex_a4.Def_Zeta23_ExplicitFormula
import Definitions.hex_9a.hex_4f.Def_Zeta23_FromPNTPlus_EulerMaclaurin
import Definitions.hex_fe.hex_76.Def_Zeta23_FromPNTPlus_Mertens
import Definitions.hex_0d.hex_26.Def_Zeta23_Hypotheses
import Definitions.hex_d0.hex_52.Def_Zeta23_LinAlg_HermitianPosPart
import Definitions.hex_db.hex_ec.Def_Zeta23_LinAlg_PosIndex
import Definitions.hex_73.hex_71.Def_Zeta23_LinAlg_Sylvester
import Definitions.hex_be.hex_8e.Def_Zeta23_LinAlg_VonNeumann
import Definitions.hex_0f.hex_aa.Def_Zeta23_Main
import Definitions.hex_26.hex_80.Def_Zeta23_Poisson
import Definitions.hex_0b.hex_e3.Def_Zeta23_PrimeSideTemp
import Definitions.hex_16.hex_8c.Def_Zeta23_Statement
import Definitions.hex_f5.hex_c2.Def_Zeta23_Statement_Seam
import Definitions.hex_72.hex_1a.Def_Zeta23_Statement_SeamClosed
import Definitions.hex_b2.hex_f2.Def_Zeta23_Tail
import Definitions.hex_f6.hex_28.Def_Zeta23_Tail_Basic
import Definitions.hex_56.hex_61.Def_Zeta23_Tail_RankOne
import Definitions.hex_15.hex_3e.Def_Zeta23_Taper_Basic
import Definitions.hex_95.hex_67.Def_Zeta23_Taper_Params
import Definitions.hex_dd.hex_ec.Def_Zeta23_TracesBoundsE
import Definitions.hex_17.hex_53.Def_Zeta23_ZeroSide
import Definitions.hex_53.hex_0a.Def_Zeta23_ZetaReflect

open Filter Topology
open Zeta23
open Assembly

theorem Zeta23.eventually_side_conditions (Z : ZeroConfig) (H : PaperInputs Z) (P : Params) (hP : P.Valid) :
    (∀ᶠ T in atTop, Z.Gz P T = P.Gp T) ∧
    (∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1) ∧
    (∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T) ∧
    Tendsto P.calE atTop (𝓝 0) := by sorry
