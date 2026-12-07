-- Prove2me | Theorems.hex_df.hex_90.Thm_LossyGBS_eq_S14
-- name    : LossyGBS.eq_S14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:19.403477+00:00
-- url     : https://prove2.me/theorems/df9063e0-c814-5243-aa71-9d2175ada4ca
-- title:
--   Eq. (S14) — error of one Gaussian replacement: $e_i\le C_*[\operatorname{Tr}(\Sigma^{-1}\Delta_i)]^2$, $C_*<0.268069$
-- statement:
--   1. **The constant** (Eq. (S17)). The cubic $\lambda^3-24\lambda^2-168\lambda+288$ has exactly one negative root $\lambda_-$. Put
--   $$C_*=\frac{24+8\sqrt{15}-2\lambda_-}{256}=0.2680684565\ldots<\frac{268069}{10^6}.$$
--   2. **Subtraction and replacement.** Let $\rho$ be a centered Gaussian state of $M$ modes with covariance $\Sigma=I/2+K$, and let $i$ be an output with $\lambda_i=\tfrac12\operatorname{Tr}(\Pi_iK)>0$. Put $\Delta=\Delta_i=K\Pi_iK/\lambda_i$, and define the displacement generator by $\chi_{D_\Delta\rho}(z)=-\tfrac12z^T\Delta z\,\chi_\rho(z)$. Then:
--      - the photon-subtracted state is $\rho_i^-=b_i\rho b_i^\dagger/\lambda_i=(I+D_\Delta)\rho$, that is, $\chi_{\rho_i^-}(z)=(1-\tfrac12z^T\Delta z)\chi_\rho(z)$;
--      - the centered Gaussian $\rho_{G,i}$ with covariance $\Sigma+\Delta$ is $e^{D_\Delta}\rho$, that is, $\chi_{\rho_{G,i}}(z)=e^{-z^T\Delta z/2}\chi_\rho(z)$;
--      - the error is bounded by
--   $$e_i=D_{\rm tr}(\rho_i^-,\rho_{G,i})\le C_*\,[\operatorname{Tr}(\Sigma^{-1}\Delta_i)]^2 .$$
--
--   This local estimate, summed over the detector label with Eq. (S13), gives the local cost bound $\sum_i\lambda_ie_i\le A_{r,\eta}\Phi$ of Eq. (S24). The constant does not depend on the number of modes.
--
--   Differences from the source:
--   - encoding: characteristic function χ_ρ(z), e^{−zᵀΣz/2} for a centered Gaussian with covariance Σ; D_tr = ½‖·‖₁ → chi = published Support50.P14.oscillatorCharacteristic (Tr ρ e^{iz·R}) re-indexed to grouped quadratures; BosonicLearn.traceDist = ½ × nuclear norm (Dependency50.P33.traceSize); reason: same convention as SM p. 6 (vacuum I/2); the nuclear norm is the trace norm on trace-class operators
--   - encoding: a centered Gaussian ρ with covariance Σ; ρ_{G,i} the Gaussian with the same covariance as ρ_i^− → any State ρ with IsGaussianState ρ 0 Σ, and every State ρG with IsGaussianState ρG 0 (Σ + ∆); reason: a Gaussian state is determined by its mean and covariance, so quantifying over all such states is the same as naming the unique one
--   - encoding: λ_− the unique negative root → lamMinus chosen among the negative roots, with clauses ∃! negative root, lamMinus < 0 and cubic(lamMinus) = 0; reason: the clauses make the choice the unique root
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eqs. (S14)–(S17), SM p. 3 (PDF 9)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace LossyGBS

/-- **Eq. (S14)** with **(S17)** (error of one Gaussian replacement; arXiv:2610.06526v1, SM p. 3,
PDF 9).
1. The cubic `λ³ − 24λ² − 168λ + 288` has a unique negative root `λ_−`, and
   `C_* = (24 + 8√15 − 2λ_−)/256 < 268069/10⁶`.
2. Let `ρ` be a centered Gaussian state of `M` modes with covariance `Σ = I/2 + K` and `i` an
   output with `λ_i = ½ Tr(Π_i K) > 0`, `∆ = ∆_i = KΠ_iK/λ_i`.  With the displacement generator
   `χ_{D_∆ρ}(z) = −½ zᵀ∆z χ_ρ(z)`: `ρ_i^− = (I + D_∆)ρ`, i.e.
   `χ_{ρ_i^−}(z) = (1 − ½ zᵀ∆z) χ_ρ(z)`; the centered Gaussian `ρ_{G,i}` with covariance `Σ + ∆` is
   `e^{D_∆}ρ`, i.e. `χ_{ρ_{G,i}}(z) = e^{−½zᵀ∆z} χ_ρ(z)`; and
   `e_i = D_tr(ρ_i^−, ρ_{G,i}) ≤ C_* [Tr(Σ⁻¹∆)]²`. -/
theorem eq_S14 :
    (∃! x : ℝ, x < 0 ∧ cstarCubic x = 0) ∧ lamMinus < 0 ∧ cstarCubic lamMinus = 0 ∧
    Cstar < 268069 / 10 ^ 6 ∧
    ∀ (M : ℕ) (S : Cov M) (ρ : State (Occupation (Fin M))),
      BosonicLearn.IsGaussianState ρ 0 S →
      ∀ i : Fin M, 0 < rate (S - vacCov M) i →
        (∀ z : Quad M → ℝ,
          chi (subtracted ρ.coefficients (S - vacCov M) i) z =
            (1 - (quadForm (jump (S - vacCov M) i) z / 2 : ℝ)) * chi ρ.coefficients z) ∧
        ∀ ρG : State (Occupation (Fin M)),
          BosonicLearn.IsGaussianState ρG 0 (S + jump (S - vacCov M) i) →
            (∀ z : Quad M → ℝ, chi ρG.coefficients z =
              (Real.exp (-(quadForm (jump (S - vacCov M) i) z / 2)) : ℂ) * chi ρ.coefficients z) ∧
            BosonicLearn.traceDist (subtracted ρ.coefficients (S - vacCov M) i) ρG.coefficients ≤
              ENNReal.ofReal (Cstar * ((S⁻¹ * jump (S - vacCov M) i).trace) ^ 2) := by sorry

end LossyGBS
