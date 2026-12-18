-- Prove2me | Theorems.hex_f6.hex_51.Thm_UniformKIV_proposition_1
-- name    : UniformKIV.proposition_1
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:25:59.759522+00:00
-- url     : https://prove2.me/theorems/f651ed87-1769-52aa-8cb6-13bb2357d61c
-- title:
--   Bias upper bound
-- statement:
--   Under the standing conditions, Assumptions 1 ($h_0=T^\alpha w_0$) and 2, $0<\mu\le\lambda\le1$ and $\mu^\beta r<\lambda^{1/2}$, for every $n$:
--   $n^{1/2}\|h_{\mu,\lambda}-h_0\|\le n^{1/2}\|h_{0,\lambda}-h_0\|/(1-C_\beta r\mu^\beta/\lambda^{1/2})\le n^{1/2}C_\alpha\lambda^\alpha\|w_0\|/(1-C_\beta r\mu^\beta/\lambda^{1/2})$, with $C_\nu=(1-\nu)^{1-\nu}\nu^\nu$.
--
--   Differences from the source:
--   - encoding: ‖T^{-α} h0‖ → ‖w0‖ for any w0 with h0 = T^α w0; reason: T need not be injective; the bound holds for every representer
--   - reading: the maintained conditions of Section 2.1 and the standing restriction µ ≤ λ ≤ 1 (p. 12) → hypotheses Standing M κx κz σ̄ (bounded measurable features, dense spans, |ε| ≤ σ̄, E(ε|Z) = 0) and µ ≤ λ ≤ 1; reason: the paper imposes these throughout (pp. 5–6, 12)
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Proposition 1, p. 17

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV

/-- **Proposition 1** (Bias upper bound). Lob, Singh and Vijaykumar, *Uniform inference for kernel
instrumental variable regression*, arXiv:2511.21603v3, Proposition 1, p. 17 (PDF 17).

Under Assumptions 1 and 2 and `µ^β r < λ^{1/2}`:
`n^{1/2}‖h_{µ,λ} - h0‖ ≤ B = n^{1/2}‖h_{0,λ} - h0‖/(1 - C_β r µ^β/λ^{1/2})
≤ n^{1/2} C_α λ^α ‖T^{-α}h0‖/(1 - C_β r µ^β/λ^{1/2})`.

**Formalization Note.** Assumption 1 is `h0 = T^α w0` (`SourceCond`) and `‖T^{-α} h0‖` is `‖w0‖`
(any representing `w0`); Assumption 2 is `LinkCond`. `C_ν = (1-ν)^{1-ν}ν^ν` (`specConst`,
Appendix C). The standing restriction `µ ≤ λ ≤ 1` (p. 12) and the maintained conditions of
Section 2.1 are hypotheses; `n` is any natural number. `B` is the middle expression. -/
theorem proposition_1 {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (μ lam : ℝ) (hμ : 0 < μ) (hμlam : μ ≤ lam) (hlam1 : lam ≤ 1)
    (hreg : μ ^ β * r < lam ^ ((1 : ℝ) / 2)) (n : ℕ) :
    Real.sqrt n * ‖hml M μ lam - M.h0‖ ≤
        Real.sqrt n * ‖h0l M lam - M.h0‖ / (1 - specConst β * r * μ ^ β / lam ^ ((1 : ℝ) / 2)) ∧
      Real.sqrt n * ‖h0l M lam - M.h0‖ / (1 - specConst β * r * μ ^ β / lam ^ ((1 : ℝ) / 2)) ≤
        Real.sqrt n * (specConst α * lam ^ α * ‖w0‖) /
          (1 - specConst β * r * μ ^ β / lam ^ ((1 : ℝ) / 2)) := by sorry

end UniformKIV
