-- Prove2me | Theorems.hex_fc.hex_20.Thm_SFTvsICL_proposition_3_6
-- name    : SFTvsICL.proposition_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:47.857787+00:00
-- url     : https://prove2.me/theorems/fc202b65-879b-5939-adb5-1c15edaf4e94
-- title:
--   Proposition 3.6 — SFT at the optimal λ beats ICL iff R ≥ R_crit (corrected: needs σ + c > 0)
-- statement:
--   Assume Assumptions 3.1, 3.2 and 3.5, $r<d$, $\tilde\sigma>0$ and $\sigma+c>0$, and let $\bar\sigma^2=\sigma^2+c^2$. Define the coverage coefficient $R=r/(d-r)$ and $\kappa=s\tau/(2\tilde\sigma^2)$. Then $\min_{\lambda\ge0}E^\lambda_{\rm SFT}\le E_{\rm ICL}$ if and only if
--   $$R\ \ge\ R_{\rm crit}=\frac{(1-\kappa)\big(2\bar\sigma^2\kappa+\pi\tau\big)^2\big(2\bar\sigma^2\kappa+\pi\kappa(\tau+m^2)+\pi\tau\big)}{\pi^3\kappa^2\tau(\tau+m^2)^2}.\qquad(3.1)$$
--
--   Differences from the source:
--   - correction: Proposition 3.6 under Assumptions 3.1, 3.2, 3.5 (any σ, c) → the premise σ + c > 0 (σ̄ > 0); reason: at σ = c = 0, Σ_pre = 0 and SFT is least squares for every λ, with error 2dσ̃²/s. Counterexample: d = 2, r = 1, τ = m = s = σ̃ = π = 1, σ = c = 0. Then κ = 1/2 and R = 1 = R_crit, so the printed condition holds. But E_SFT = 4 > 3 = r(τ + m²) + (d − r)τ = E_ICL. The proof uses the C.1 formula, which needs σ̄ > 0. Excluded case: σ = c = 0
--   - reading: SFT 'with the optimal regularization parameter λ*' → inf_{λ ≥ 0} E^λ_SFT (ℝ≥0∞ infimum); reason: λ* minimizes E^λ_SFT over λ ≥ 0 (p. 58), so the minimum is the infimum
--   - reading: personalization noise ε̃_i ~ N(0, σ̃²) of (2.3) → σ̃ > 0; reason: the SFT loss (2.4) divides by σ̃², and the ICL inverse (X̃Σ_preX̃ᵀ + σ̃²I)⁻¹ needs σ̃ > 0 when X̃Σ_preX̃ᵀ is singular; the paper uses the noisy model throughout
--   - encoding: σ (noise standard deviation) and c with ‖x_i‖²_{Σθ} = c² (Assumption 3.2) → 0 ≤ σ and 0 ≤ c; reason: a standard deviation and a norm are nonnegative; only σ², c² and the sign condition σ + c > 0 enter
--   - encoding: task prior θ_i ~ N(μθ, Σθ) (p. 5) → Σθ positive semidefinite; the law is multivariateGaussian μθ Σθ; reason: a covariance matrix is positive semidefinite (Mathlib's multivariateGaussian is a Dirac mass otherwise)
--   - encoding: E_a = E‖θ* − θ̂_a‖² (2.5), expectation over θ* and the estimator (θ_pre is random: the proofs use Cov(θ_pre) = Σ_pre, pp. 41–43) → a lower Lebesgue integral in ℝ≥0∞ under the product law of θ_i ~ N(μθ, Σθ), ε_i ~ N(0, σ²), θ* ~ N(0, Σ*), ε̃_i ~ N(0, σ̃²) and the estimator noise N(0, Σ_a), all independent (sampleLaw, mse); reason: the integrand is nonnegative, so the lower integral is the expectation and has no junk value; independence of all sources is the model of Section 2.1
--   - encoding: Moore–Penrose pseudoinverse (·)†; indices i ∈ [d], i ∈ [r] → pinv defined by the four Penrose equations; i : Fin d stands for i + 1, so 'i ≤ r' is (i : ℕ) < r; reason: the Penrose equations determine A† uniquely; index shift only
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition 3.6, p. 13

import Mathlib
import Definitions.hex_da.hex_aa.Def_SFTvsICL_Stat

namespace SFTvsICL

open Matrix MeasureTheory
open scoped ENNReal

/-- **Proposition 3.6** (arXiv:2607.14371v1, p. 13), with the premise `σ + c > 0` (`σ̄ > 0`).
Under Assumptions 3.1, 3.2 and 3.5 (with `r < d`), let `R = r/(d − r)`, `κ = sτ/(2σ̃²)` and
`R_crit = (1 − κ)(2σ̄²κ + πτ)²(2σ̄²κ + πκ(τ + m²) + πτ)/(π³κ²τ(τ + m²)²)` (3.1). Then SFT with the
optimal regularization, `min_{λ ≥ 0} E^λ_SFT`, has error at most `E_ICL` iff `R ≥ R_crit`. -/
theorem proposition_3_6 {N Nt d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (Xt : Matrix (Fin Nt) (Fin d) ℝ) (μθ : Vec d) (Sth Sstar V : Matrix (Fin d) (Fin d) ℝ)
    (sig c sigt : ℝ) (pv s τv : Fin d → ℝ) (τ s0 m piv : ℝ) (hSth : Sth.PosSemidef)
    (hsig : 0 ≤ sig) (hc : 0 ≤ c) (hsigc : 0 < sig + c) (hsigt : 0 < sigt) (hrd : r < d)
    (h31 : Assumption31 X Xt Sstar V r pv s τv) (h32 : Assumption32 X Sth c)
    (h35 : Assumption35 V μθ r pv s τv τ s0 m piv) :
    let sb2 := sig ^ 2 + c ^ 2
    let κ := s0 * τ / (2 * sigt ^ 2)
    let Rcrit := (1 - κ) * (2 * sb2 * κ + piv * τ) ^ 2 *
        (2 * sb2 * κ + piv * κ * (τ + m ^ 2) + piv * τ) / (piv ^ 3 * κ ^ 2 * τ * (τ + m ^ 2) ^ 2)
    ((⨅ (lam : ℝ) (_ : 0 ≤ lam), errSFT X Xt μθ Sth sig Sstar sigt lam) ≤
        errICL X Xt μθ Sth sig Sstar sigt ↔
      Rcrit ≤ (r : ℝ) / ((d : ℝ) - r)) := by sorry

end SFTvsICL
