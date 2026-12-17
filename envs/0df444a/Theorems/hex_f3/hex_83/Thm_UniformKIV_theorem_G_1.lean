-- Prove2me | Theorems.hex_f3.hex_83.Thm_UniformKIV_theorem_G_1
-- name    : UniformKIV.theorem_G_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:13.699439+00:00
-- url     : https://prove2.me/theorems/f3835868-d1c1-51c7-89a1-88fc22e00020
-- title:
--   Gaussian approximation, appendix form (corrected: Assumption D.1 added)
-- statement:
--   There are $C,c_1^*,c_2^*>0$ depending only on the fixed constants such that, for every model with the standing conditions, polynomial decay of $S_x$, $S_z$, Assumptions 1–2 with $\|w_0\|\le W$ and $r\mu^\beta\le\bar\delta\lambda^{1/2}$, $\mu\le\lambda$, Assumption D.1 with $c_1\le c_1^*$, $c_2\le c_2^*$, Assumption D.2, $\eta\in(0,1)$ and $\|U_i\|\le\tilde M/\sqrt{\lambda\mu}$ a.s.: there exist i.i.d. Gaussian $Z_1,\dots,Z_n$ in $H_x$ with covariance $\Sigma$, on a common probability space with the data, such that with probability at least $1-\eta$,
--   $\|\sqrt n(\hat h-h_{\mu,\lambda})-n^{-1/2}\sum_iZ_i\|\le C\{Q_\bullet(n,\lambda,\mu)\tilde M\,l(\eta/18)+Q_{res}\}$.
--
--   Differences from the source:
--   - correction: Theorem G.1 / Theorem 2 hypotheses (no Assumption D.1) → Assumption D.1 added, with thresholds c1 ≤ c1*, c2 ≤ c2*; reason: the proof bounds the local widths σ(Σ,m) by Lemma D.4, whose hypotheses include Assumption D.1
--   - reading: the conditions of Proposition 1 / assumptions for the bias upper bound ("Proposition C.4") → Assumptions 1–2 with r µ^β/λ^{1/2} ≤ δ̄ < 1 and ‖w0‖ ≤ W (δ̄, W fixed constants); reason: "Proposition C.4" is Lemma C.4; a uniform constant needs the ratio bounded away from 1 and ‖T^{-α}h0‖ bounded
--   - reading: ν_s(S_x) ≍ ω_x s^{-1/(ρx-1)}, ν_s(S_z) ≍ ω_z s^{-1/(ρz-1)} (Assumptions G.1–G.2, ρ ∈ [1,2]) → PolyDecay with the two constants of ≍ explicit and ρ ∈ (1,2]; reason: ρ = 1 makes the exponent undefined; the constants of ≍ are part of the decay's constants
--   - reading: n sufficiently large → Assumption D.2, every l(·) evaluated at the statement's η; reason: Assumption D.2 is the paper's sample-size condition
--   - reading: ‖U_i‖ ≲ 1/√(λµ), with M̃ in the bound → ‖U_i‖ ≤ M̃/√(λµ) almost surely, M̃ > 0 the constant appearing in the conclusion; reason: "M̃ encompasses all constants in the upper bound" (p. 93)
--   - reading: ≲ (inequality up to a suppressed constant) → ≤ C · with one C > 0 quantified before the model, depending only on the fixed constants; reason: the proofs suppress only constants depending on the fixed constants; trap 8 order
--   - reading: the maintained conditions of Section 2.1 and the standing restriction µ ≤ λ ≤ 1 (p. 12) → hypotheses Standing M κx κz σ̄ and µ ≤ λ; λ < 1 is part of Assumption D.1; reason: the paper imposes these throughout (pp. 5–6, 12)
--   - encoding: a sequence (Z_i) of Gaussians in H_x with covariance Σ → a coupling π of the sample law with ν^{⊗n}, ν Gaussian with covariance Σ; reason: Z_i must live on the data's probability space
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Theorem G.1, p. 91

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV

universe u₁ u₂ u₃ u₄

/-- **Theorem G.1** (Gaussian approximation) — corrected. Lob, Singh and Vijaykumar, *Uniform
inference for kernel instrumental variable regression*, arXiv:2511.21603v3, Theorem G.1,
pp. 91–92 (PDF 91–92).

Under Assumption D.2, Assumptions G.1–G.2, `‖U_i‖ ≲ 1/√(λµ)` and the bias assumptions, there is a
sequence `(Z_i)_{1≤i≤n}` of Gaussians in `H_x` with covariance `Σ` such that with probability `1-η`,
`‖√n(ĥ - h_{µ,λ}) - n^{-1/2} Σ_i Z_i‖ ≲ Q•(n,λ,µ) M̃ l(η/18) + Q_res`.

**Formalization Note.** `≲` is `≤ C ·` with `C > 0` chosen before the model, depending only on the fixed
constants. `M̃` is the constant of the hypothesis `‖U_i‖ ≲ 1/√(λµ)`, made explicit as
`‖U_i‖ ≤ M̃/√(λµ)` a.s. ("`M̃` encompasses all constants in the upper bound", p. 93). The
"conditions of Proposition 1"/"assumptions for the bias upper bound" (Lemma C.4; "Proposition C.4"
is a typo for it) are Assumptions 1–2 with `r µ^β/λ^{1/2} ≤ δ̄ < 1` and `‖w0‖ ≤ W`; the decay
conditions are `PolyDecay` with explicit `≍` constants; "n sufficiently large" is Assumption D.2,
with every `l(·)` evaluated at the statement's `η`. Correction: the proof bounds `σ(Σ,m)` by
Lemma D.4, whose hypotheses include Assumption D.1; it is added, read with thresholds
`c1 ≤ c1*`, `c2 ≤ c2*` as in Lemma D.4. The sequence `(Z_i)` lives on the same probability
space as the data: a coupling `π` of the sample law with the law of `(Z_1, …, Z_n)`, the `Z_i`
i.i.d. Gaussian with covariance `Σ` (so `n^{-1/2} Σ Z_i` is again Gaussian with covariance `Σ`,
as Theorem 2 uses). `Q_res` uses `l(η/6) = log(12/η)`. -/
theorem theorem_G_1 :
    ∀ (κx κz σbar α β r W δbar ρx ρz ωx ωz clx cux clz cuz : ℝ), 0 ≤ δbar → δbar < 1 →
    ∃ C > (0 : ℝ), ∃ c1s > (0 : ℝ), ∃ c2s > (0 : ℝ),
    ∀ {𝒵 : Type u₁} {𝒳 : Type u₂} {Hx : Type u₃} {Hz : Type u₄}
      [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
      [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
      [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
      [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
      [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
      (M : KIVModel 𝒵 𝒳 Hx Hz), Standing M κx κz σbar →
      PolyDecay (Sx M) ρx ωx clx cux → PolyDecay (Sz M) ρz ωz clz cuz →
      ∀ w0 : Hx, SourceCond M α w0 → ‖w0‖ ≤ W → LinkCond M β r →
      ∀ (n : ℕ) (μ lam η Mt c1 c2 : ℝ), μ ≤ lam → 0 < η → η < 1 →
        r * μ ^ β ≤ δbar * lam ^ ((1 : ℝ) / 2) →
        AssumptionD1 α μ lam c1 c2 → c1 ≤ c1s → c2 ≤ c2s →
        AssumptionD2 M κx κz n μ lam η →
        0 < Mt → (∀ᵐ o ∂M.P, ‖U M μ lam o‖ ≤ Mt / Real.sqrt (lam * μ)) →
        ∃ (ν : Measure Hx) (π : Measure ((Fin n → 𝒵 × 𝒳 × ℝ) × (Fin n → Hx))),
          IsGaussianWithCov ν (SigmaU M μ lam) ∧ IsProbabilityMeasure π ∧
          π.map Prod.fst = sampleLaw M n ∧ π.map Prod.snd = Measure.pi (fun _ : Fin n => ν) ∧
          1 - η ≤ (π {p | ‖Real.sqrt n • (hHat M n p.1 μ lam - hml M μ lam) -
              (Real.sqrt n)⁻¹ • ∑ i, p.2 i‖ ≤
            C * (Qdot M n μ lam * Mt * lfun (η / 18) + Qres M n μ lam η)}).toReal := by sorry

end UniformKIV
