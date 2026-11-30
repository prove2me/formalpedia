-- Prove2me | Theorems.hex_fd.hex_fd.Thm_Auto_fourScaleGaussianKernel
-- name    : Auto.fourScaleGaussianKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:52.972185+00:00
-- url     : https://prove2.me/theorems/fdfd8cc0-2fbc-588d-a971-e835a726235d
-- title:
--   Auto: four Scale Gaussian Kernel
-- statement:
--   **Proposition (four scale Gaussian kernel estimate).**
--
--   Let $c>0$, $N\in \mathbb N$ with $N\geq 2$ and assume that $\phi$ is a $W_0(\mathbb{R})$ function
--   such that
--   $\widehat{\phi}$ is supported in $[-1,1]$ and equal to $1$ on $[-1/2,1/2]$ and $\widehat{\phi}$ is
--   $N$ times continuously differentiable and $\max_{0\leq m \leq N} \|\widehat{\phi}^{(m)}\|_{\infty}
--   \leq c$.
--   Let $\mu_\pm,\lambda_\pm\in\mathbb R$ be positive and satisfy (`E:assumption-on-mu-lambda`), let
--   $\nu\in [-1,0)$ and let $\rho$ be defined by (`E:definition-rho`).
--   Then $\rho \in W_0(\mathbb{R})$ and for every $x\in\mathbb{R}$,
--
--   $$
--   |\rho(x)| \le cC_{\text{four scale Gaussian kernel estimate},N} (\langle x\rangle^N_{(\lambda_-)} +
--   \langle x\rangle^N_{(\lambda_+)}),
--   $$
--
--   where
--
--   $$
--   C_{\text{four scale Gaussian kernel estimate},N} =
--   2C_{\text{lem:smoothdecay2},N}
--   \max(C_{\text{L:gaussian-bump-estimate},0},C_{\text{L:gaussian-bump-estimate},N})
--   +2^N\max(C_{\text{L:second-gaussian-estimate},0},C_{\text{L:second-gaussian-estimate},N}).
--   $$
--
--   See also `Auto.fourScaleGaussianKernel`,
--   `Auto.smoothDecay2`,
--   `Auto.gaussianBumpEstimate`,
--   `Auto.secondGaussianEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15427-L15537
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15427-L15537

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.fourScaleGaussianKernel (c : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (phi phiHat : ℝ → ℂ) (hphiW0 : MemW0 phi)
    (hphiHat : phiHat = FourierTransform.fourier phi) (hc : 0 < c)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hplateau : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat xi = 1)
    (hphi : ContDiff ℝ N phiHat)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (muMinus muPlus lambdaMinus lambdaPlus nu : ℝ)
    (hmuMinus : 0 < muMinus) (hmuPlus : 0 < muPlus)
    (hlambdaMinus : 0 < lambdaMinus) (hlambdaPlus : 0 < lambdaPlus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧ 2 * lambdaMinus ≤ lambdaPlus ∧
      lambdaPlus ≤ muPlus)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    MemW0 (fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu) ∧
      ∀ x : ℝ, ‖fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu x‖ ≤
        c * C_fourScaleGaussianKernel N *
          (scaledBracketBump N lambdaMinus x + scaledBracketBump N lambdaPlus x) := by sorry
