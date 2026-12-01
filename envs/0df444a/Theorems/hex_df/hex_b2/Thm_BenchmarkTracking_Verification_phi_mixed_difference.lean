-- Prove2me | Theorems.hex_df.hex_b2.Thm_BenchmarkTracking_Verification_phi_mixed_difference
-- name    : BenchmarkTracking.Verification.phi_mixed_difference
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T06:06:13.859462+00:00
-- url     : https://prove2.me/theorems/dfb2b789-33aa-5b2c-a870-1c891304d6e2
-- title:
--   Mixed differences of $\varphi$ are bounded by $\beta|\Delta r||\Delta h|$
-- statement:
--   **Mixed-difference bound for $\varphi$** (integrated form of the bound $|\varphi_{rh}|\le\beta$ coming from (3.32)).
--
--   Assume the standing assumptions of the model, $\rho>0$ and $\sigma_B\neq 0$, and let $B=(B^0,B^1,B^2)$ be a standard three-dimensional Brownian motion. Let
--
--   $$
--   \varphi(r,h) = -\beta\,\mathbb E\Big[\int_0^\infty e^{-\rho s - R^r_s}\,dG^h_s\Big],\qquad (r,h)\in\mathbb R_+^2,
--   $$
--
--   be the function (3.13). Here $R^r$ is the reflected drifted Brownian motion (3.2) started at $r$, and $G^h$ is the regulator of the reflected process (3.14) started at $h$. Then for all $r_1,r_2,h_1,h_2\ge 0$,
--
--   $$
--   \big|\varphi(r_1,h_1)-\varphi(r_2,h_1)-\varphi(r_1,h_2)+\varphi(r_2,h_2)\big|\le \beta\,|r_1-r_2|\,|h_1-h_2| .
--   $$
--
--   By (3.32), $\varphi_{rh}(r,h)=-\beta\,\mathbb E[e^{-\rho\eta_h-R^r_{\eta_h}}\mathbf 1_{\{\eta_h<\tau_r\}}]$ takes values in $[-\beta,0]$. The rectangle difference above is the integral of $\varphi_{rh}$ over $[r_1,r_2]\times[h_1,h_2]$, which gives the inequality. Pathwise, it reflects two facts:
--
--   1. $r\mapsto e^{-R^r_s}$ is $1$-Lipschitz.
--   2. For $h_1\le h_2$, the difference $G^{h_1}-G^{h_2}$ is nondecreasing with total increase at most $h_2-h_1$.
--
--   Together with Lemma 3.4, it yields the bound $|\varphi_{rh}|\le\beta$ used on p. 17 to show that $\psi$ is bounded.
--
--   **Formalization Note** $\varphi$ is `phiRep`; the expectation is a lower Lebesgue integral converted with `toReal`. Lemma 3.4 asserts that it is finite.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, p. 11, eq. (3.32) in the proof of Lemma 3.4 (integrated over a rectangle); phi defined in (3.13), G^h on p. 13

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem phi_mixed_difference {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r₁ r₂ h₁ h₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ h₁ → 0 ≤ h₂ →
      |phiRep M ρ Pr B r₁ h₁ - phiRep M ρ Pr B r₂ h₁ - phiRep M ρ Pr B r₁ h₂ + phiRep M ρ Pr B r₂ h₂|
        ≤ M.beta * |r₁ - r₂| * |h₁ - h₂| := by sorry

end BenchmarkTracking.Verification
