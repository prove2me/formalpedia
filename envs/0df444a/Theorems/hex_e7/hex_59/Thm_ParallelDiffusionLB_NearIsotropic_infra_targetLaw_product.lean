-- Prove2me | Theorems.hex_e7.hex_59.Thm_ParallelDiffusionLB_NearIsotropic_infra_targetLaw_product
-- name    : ParallelDiffusionLB.NearIsotropic.infra_targetLaw_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:36:03.643724+00:00
-- url     : https://prove2.me/theorems/e759d325-1f7f-5f97-acec-9036738043ed
-- title:
--   The smoothed product target is the product of smoothed blocks
-- statement:
--   For a layout and books $S=(S_1,\dots,S_B)$ and any $\tau\in\mathbb R$, the smoothed product law $\pi^S_\tau=\mu_S*N(0,\tau^2I_d)$ is the pushforward of
--   $$\Big(\bigotimes_{j=1}^B p^{S_j}_\tau\Big)\otimes q^{(d_{\rm pad})}_\tau$$
--   under concatenation, where $p^{S_j}_\tau$ is the smoothed codebook law of block $j$ and $q^{(d_{\rm pad})}_\tau$ is the smoothed uniform-sign law on the padding coordinates. In particular, the blocks of a sample from $\pi^S_\tau$ are independent with laws $p^{S_j}_\tau$.
--
--   **Formalization Note.** Measures on Euclidean spaces carry their Borel $\sigma$-algebras; `uniformFinset C` is the equal-weight law on a finite set, `smoothLaw μ τ` is the law of $Y+\tau Z$ and `smoothDensity μ τ` its explicit Gaussian-convolution density.
-- source:
--   Wang–Kou, Lower Bounds for Parallel Diffusion Sampling, STOC 2027 submission #660, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/660.pdf, Appendix A eq. (10), p. 18 and §2.3 ("Gaussian smoothing preserves product structure"), p. 6

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace ParallelDiffusionLB.NearIsotropic
theorem infra_targetLaw_product (L : Layout) (S : L.Books) (τ : ℝ) :
    L.targetLaw S τ = ((Measure.pi fun j => blockLaw (S j) τ).prod (nullLaw L.pad τ)).map
      (fun p => L.join p.1 p.2) := by sorry
end ParallelDiffusionLB.NearIsotropic
