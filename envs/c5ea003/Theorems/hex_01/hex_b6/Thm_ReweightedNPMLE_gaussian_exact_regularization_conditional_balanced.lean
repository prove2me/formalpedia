-- Prove2me | Theorems.hex_01.hex_b6.Thm_ReweightedNPMLE_gaussian_exact_regularization_conditional_balanced
-- name    : ReweightedNPMLE.gaussian_exact_regularization_conditional_balanced
-- status  : Proved
-- author  : @Hansheng Jiang
-- created : 2026-11-26T03:50:22.921397+00:00
-- url     : https://prove2.me/theorems/01b60c1b-e19e-4e98-92de-012be94dd00a
-- title:
--   Conditional exact sparsity and fit control with balanced perturbations
-- statement:
--   Let $d,n\ge0$ be integers, let $\Theta$ be a nonempty compact metric space with its Borel $\sigma$-algebra, and let $\theta:\Theta\to\mathbb R^d$ be continuous. Write $\varphi_d$ for the standard Gaussian density and, for a Borel probability measure $\mu$ on $\Theta$, put
--   $$
--   f_\mu(x)=\int_\Theta\varphi_d(x-\theta(a))\,d\mu(a),\qquad
--   \ell_w(x,\mu)=\sum_{i=1}^n w_i\log f_\mu(x_i).
--   $$
--   Here $x=(x_1,\ldots,x_n)$ is a data vector and $w\in\mathbb R^n$ is a weight vector. Let $\mathcal M_w(x)$ denote all maximizers of $\ell_w(x,\cdot)$ over probability measures on $\Theta$, and let $\mathbf1$ denote unit weights.
--
--   For two mixing laws $\nu,\mu_0$, define the ordinary likelihood gap and squared log-ratio discrepancy by
--   $$
--   D_x(\nu,\mu_0)=\ell_{\mathbf1}(x,\mu_0)-\ell_{\mathbf1}(x,\nu),\qquad
--   R_x(\nu,\mu_0)=\sum_{i=1}^n\left(\log\frac{f_\nu(x_i)}{f_{\mu_0}(x_i)}\right)^2.
--   $$
--
--   Assume $S,b\ge0$, that $\theta$ is injective, and that $\|\theta(a)\|\le S$ for every $a\in\Theta$. For all sufficiently large $n$, define
--   $$
--   a_{d,n}=\left(\frac{\log n}{\log\log n}\right)^d+\log n,\qquad
--   \alpha_{d,n}=a_{d,n}\log n,\qquad
--   T_{d,S,b,n}=S+\sqrt d\sqrt{2(b+4)\log n}.
--   $$
--   Write $B_{d,b}=10^7(1+161^d+b+4)$.
--   For every sufficiently large $n$ there is a Borel set $X_n\subseteq(\mathbb R^d)^n$ with Lebesgue-null complement. For each $x\in X_n$ satisfying $\max_i\|x_i\|\le T_{d,S,b,n}$, there is a Borel weight event $G$ with
--   $$
--   \Pr(W\notin G)\le3n^{-(b+2)},
--   \qquad W_i\text{ independent Gamma}(\alpha_{d,n},\alpha_{d,n})
--   $$
--   (shape and rate). For every $w\in G$, all weights are positive and
--   $$
--   \max_i|w_i-1|\le\frac{2\sqrt{b+4}}{\sqrt{a_{d,n}}}.
--   $$
--   There is a unique probability-law maximizer $\mu$, with
--   $$
--   \mathcal M_w(x)=\{\mu\},\qquad
--   \operatorname{supp}(\mu)\text{ finite},\qquad
--   |\operatorname{supp}(\mu)|\le B_{d,b}a_{d,n}.
--   $$
--   Moreover, for every ordinary NPMLE $\mu_0\in\mathcal M_{\mathbf1}(x)$,
--   $$
--   0\le D_x(\mu,\mu_0)\le\frac{B_{d,b}}{\log n},\qquad
--   R_x(\mu,\mu_0)\le\frac{B_{d,b}}{\log n}.
--   $$
--
--   This supplies the conditional structural component of the main theorem: exact uniqueness and finite sparsity coexist with vanishing perturbations and ordinary-fit error on one common weight event.
-- source:
--   https://github.com/hanshengjiang/reweighted-npmle-lean/blob/5af8d16822c5a8a3f032b13eb95daea40f307484/ReweightedNPMLE/GaussianExactRegularization.lean#L101-L241

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Filter.Finite
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Definitions.hex_c0.hex_02.Def_ReweightedNPMLE_CompactConvexHull
import Definitions.hex_fb.hex_38.Def_ReweightedNPMLE_DirichletIndependence
import Definitions.hex_04.hex_a6.Def_ReweightedNPMLE_EuclideanLocationNet
import Definitions.hex_31.hex_61.Def_ReweightedNPMLE_ExtremeSupport
import Definitions.hex_1d.hex_98.Def_ReweightedNPMLE_FiniteOptimizerFiber
import Definitions.hex_9f.hex_9b.Def_ReweightedNPMLE_FittedContact
import Definitions.hex_61.hex_70.Def_ReweightedNPMLE_FittedEnvelope
import Definitions.hex_19.hex_a7.Def_ReweightedNPMLE_FittedGeometry
import Definitions.hex_06.hex_aa.Def_ReweightedNPMLE_FittedHessian
import Definitions.hex_48.hex_65.Def_ReweightedNPMLE_FittedLocalization
import Definitions.hex_a6.hex_4b.Def_ReweightedNPMLE_FittedRegularity
import Definitions.hex_c0.hex_d7.Def_ReweightedNPMLE_FullEffectiveDimension
import Definitions.hex_da.hex_19.Def_ReweightedNPMLE_GammaEffectiveEvent
import Definitions.hex_7d.hex_b2.Def_ReweightedNPMLE_Gaussian
import Definitions.hex_3e.hex_2a.Def_ReweightedNPMLE_GaussianExactRegularization
import Definitions.hex_5e.hex_36.Def_ReweightedNPMLE_GaussianFiniteNet
import Definitions.hex_1b.hex_1b.Def_ReweightedNPMLE_GaussianGenericity
import Definitions.hex_ab.hex_16.Def_ReweightedNPMLE_GaussianIncidence
import Definitions.hex_ca.hex_61.Def_ReweightedNPMLE_GaussianMixtureHellinger
import Definitions.hex_21.hex_df.Def_ReweightedNPMLE_GaussianMixtureMeasure
import Definitions.hex_38.hex_30.Def_ReweightedNPMLE_GaussianNearMLE
import Definitions.hex_ea.hex_af.Def_ReweightedNPMLE_GaussianNearMLERate
import Definitions.hex_f4.hex_e4.Def_ReweightedNPMLE_GaussianPaperScales
import Definitions.hex_63.hex_7c.Def_ReweightedNPMLE_GaussianRadius
import Definitions.hex_52.hex_84.Def_ReweightedNPMLE_GaussianStructural
import Definitions.hex_1a.hex_ec.Def_ReweightedNPMLE_GaussianWidth
import Definitions.hex_32.hex_db.Def_ReweightedNPMLE_Hellinger
import Definitions.hex_66.hex_58.Def_ReweightedNPMLE_IncidenceJacobian
import Definitions.hex_4c.hex_54.Def_ReweightedNPMLE_MeasureExtremeSupport
import Definitions.hex_d9.hex_14.Def_ReweightedNPMLE_MeasureFiberPerturbation
import Definitions.hex_04.hex_69.Def_ReweightedNPMLE_PolynomialMoments
import Definitions.hex_a2.hex_c8.Def_ReweightedNPMLE_ProbabilityFiberGeometry
import Definitions.hex_a5.hex_f9.Def_ReweightedNPMLE_ProbabilityOptimizerFiber
import Definitions.hex_8c.hex_56.Def_ReweightedNPMLE_SimplexGrid
import Definitions.hex_00.hex_6c.Def_ReweightedNPMLE_SupportSensitivity
import Definitions.hex_96.hex_fb.Def_ReweightedNPMLE_Weights

/-!
# Gaussian exact regularization

This module assembles the structural Gaussian result at the paper's actual
balanced concentration. Its optimizer sets consist of all probability laws,
not just finite atomic measures. Statistical risk is assembled separately.
-/

open Set Filter MeasureTheory
open scoped BigOperators Topology

open ReweightedNPMLE

theorem ReweightedNPMLE.gaussian_exact_regularization_conditional_balanced {Θ : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (d : ℕ) {S b : ℝ} (hS : 0 ≤ S) (hb : 0 ≤ b)
    (θ : Θ → Point d) (hθ : Continuous θ) (hθinj : Function.Injective θ)
    (hθbound : ∀ a, ‖θ a‖ ≤ S) :
    ∀ᶠ n : ℕ in atTop,
      ∃ X : Set (Fin n → Point d), MeasurableSet X ∧ volume Xᶜ = 0 ∧
      ∀ x ∈ X, (∀ i, ‖x i‖ ≤ gaussianPaperSampleRadius d S b n) →
      ∃ G : Set (Fin n → ℝ), MeasurableSet G ∧
        (gammaProductMeasure n (gaussianPaperBalancedShape d n)
          (gaussianPaperBalancedShape d n)).real Gᶜ ≤ 3 * (n : ℝ) ^ (-(b + 2)) ∧
      ∀ w ∈ G,
        (∀ i, |w i - 1| ≤ (2 * Real.sqrt (b + 4)) /
          Real.sqrt (gaussianPaperAugmentedDimension d n)) ∧
        w ∈ positiveVectors n ∧
        ∃ μ : ProbabilityMeasure Θ,
          {ν : ProbabilityMeasure Θ | IsMaxOn univ (fun ρ : ProbabilityMeasure Θ ↦
            weightedLogLikelihood w
              (probabilityMixtureValue (fun a i ↦ gaussianKernel d (x i) (θ a)) ρ)) ν} = {μ} ∧
          (μ : Measure Θ).support.Finite ∧
          ((μ : Measure Θ).support.ncard : ℝ) ≤
            gaussianPaperSupportConstant d 40 b * gaussianPaperAugmentedDimension d n ∧
          ∀ μ₀ : ProbabilityMeasure Θ,
            IsMaxOn univ (fun ρ : ProbabilityMeasure Θ ↦ weightedLogLikelihood 1
              (probabilityMixtureValue (fun a i ↦ gaussianKernel d (x i) (θ a)) ρ)) μ₀ →
            let f₀ := probabilityMixtureValue (fun a i ↦ gaussianKernel d (x i) (θ a)) μ₀
            let f := probabilityMixtureValue (fun a i ↦ gaussianKernel d (x i) (θ a)) μ
            0 ≤ weightedLogLikelihood 1 f₀ - weightedLogLikelihood 1 f ∧
            weightedLogLikelihood 1 f₀ - weightedLogLikelihood 1 f ≤
              gaussianPaperSupportConstant d 40 b / Real.log n ∧
            (∑ i, (Real.log (f i / f₀ i)) ^ 2) ≤
              gaussianPaperSupportConstant d 40 b / Real.log n := by sorry
