-- Prove2me | Theorems.hex_f0.hex_0a.Thm_UniformKIV_feasible_bootstrap_asymptotic
-- name    : UniformKIV.feasible_bootstrap_asymptotic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:44:37.723496+00:00
-- url     : https://prove2.me/theorems/f00aaa91-3491-5c18-a6f9-1746eb27edbc
-- title:
--   Feasible bootstrap error at polynomial relative accuracy
-- statement:
--   Assume the hypotheses of Theorem 1 as corrected in this mission, including the well-specified first stage, in the regime $\lambda_n=\mu_n^{\iota}$. Write $\tilde m_n=\tilde m(\lambda_n,\mu_n)$, and consider the two multiplier processes built from the same i.i.d. $N(0,1)$ multipliers $(h_{ij})$:
--
--   1. the feasible bootstrap $B=\frac1n\sum_{i,j}h_{ij}(\hat V_i-\hat V_j)/\sqrt2$ of Algorithm 2;
--   2. its infeasible counterpart $Z_B=\frac1n\sum_{i,j}h_{ij}(V_i-V_j)/\sqrt2$, which uses the population operators.
--
--   Then there are constants $a,K>0$ such that for all sufficiently large $n$
--
--   $$P_D\Big[\,P\big(\|B-Z_B\|_{H_x}>Kn^{-a}\tilde m_n^{1/2}\,\big|\,D\big)>\tfrac1{2n}\Big]\le\frac1{2n}.$$
--
--   The inner probability is over the multipliers for a fixed sample $D$; the outer one is over the sample.
--
--   This is the feasible-bootstrap step of Theorem H.1. Theorem F.1 and Lemma H.1 bound $\|B-Z_B\|$ with high probability over the data and the multipliers jointly. The rate verification of Appendix I.2 under Tables 2 and 3 makes that bound $O(n^{-\varepsilon})$ relative to $\tilde m^{1/2}$. Markov's inequality then converts the joint statement into the conditional one.
--
--   **Formalization Note.** Both probabilities are written with strict inequalities in complement form. The inner probability is the multiplier law `multLaw n` applied to the set of multiplier matrices for which the error exceeds the threshold.
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603, Theorem F.1 (p. 86), Lemma H.1 (p. 94), proof of Theorem H.1 (p. 97), and the rate verification of Appendix I.2 with Tables 2-3 (pp. 98-103).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory
open Filter UniformKIV

theorem UniformKIV.feasible_bootstrap_asymptotic {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (hWS : ∀ f : Hx, ∃ u : Hz, condExp zSigma M.P (fun o => ⟪f, M.ψ o.2.1⟫_ℝ) =ᵐ[M.P]
      fun o => ⟪u, M.ϕ o.1⟫_ℝ)
    (ρx ρz ωx ωz clx cux clz cuz : ℝ)
    (hGx : PolyDecay (Sx M) ρx ωx clx cux) (hGz : PolyDecay (Sz M) ρz ωz clz cuz)
    (ι : ℝ) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (μ lam : ℕ → ℝ)
    (hregime : ∀ n, lam n = μ n ^ ι)
    (hA3 : ∃ cm : ℝ, ∀ n, StrongInstrument M (μ n) (lam n) cm ρx)
    (hD1 : ∃ c1 c2 : ℝ, ∀ n, AssumptionD1 α (μ n) (lam n) c1 c2)
    (hbias : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → μ n ^ β * r < lam n ^ ((1 : ℝ) / 2))
    (hTable2 : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * lam n ^ (-(ρx + 2 * α)) ∧
      μ n ^ (-1 : ℝ) * lam n ^ (-(3 * ρx - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 : ℝ) * lam n ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + 2 * ρz)) * lam n ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + ρz)) * lam n ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-3 : ℝ) * lam n ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(3 / 2 + ρz)) * lam n ^ (α - 1 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 / 3 - 2 / 3 * ρz) * lam n ^ (-4 / 3 + ρx / 3) ≤ K * (n : ℝ) ^ (1 - ε))
    (hTable3 : 2 * ρx < 3 + 2 * α - 1 / ι ∧ ρx + 2 * α > 1 / ι ∧
      ι * (4 * α + 2 * ρx - 2) > 4 ∧ ι * (4 * α + 2 * ρx - 1) > 1 + 2 * ρz ∧
      ι * (4 * α + 3 * ρx - 3) > 2 * (1 + ρz) ∧ ι * (2 * α + 2 * ρx - 2) > 3 ∧
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4) :
    ∃ (a K : ℝ), 0 < a ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (sampleLaw M n {D | 1 / (2 * (n : ℝ)) < (multLaw n {hm | K * (n : ℝ) ^ (-a) *
          Real.sqrt (mtilde M (μ n) (lam n)) <
          ‖bootB M n D (μ n) (lam n) hm - ZB M n D (μ n) (lam n) hm‖}).toReal}).toReal ≤
        1 / (2 * (n : ℝ)) := by sorry
