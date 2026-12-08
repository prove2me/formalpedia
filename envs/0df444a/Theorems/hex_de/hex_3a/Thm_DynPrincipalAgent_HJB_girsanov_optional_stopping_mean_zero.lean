-- Prove2me | Theorems.hex_de.hex_3a.Thm_DynPrincipalAgent_HJB_girsanov_optional_stopping_mean_zero
-- name    : DynPrincipalAgent.HJB.girsanov_optional_stopping_mean_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:10:51.580583+00:00
-- url     : https://prove2.me/theorems/de3a8905-bf09-5b07-91f3-04032ea70f07
-- title:
--   Optional stopping under the Girsanov measure: $\mathbb E^{\mathbb P^\alpha}\big[\int_t^\sigma Z\,dB^\alpha\big]=0$
-- statement:
--   Let $B$ be a Brownian motion with filtration $\mathbb F^t$ (increments after $t$), and let $t<T$. Let $Z$ be a progressively measurable process satisfying the BMO bound
--
--   $$
--   \mathbb E\Big[\mathbf 1_A\int_s^T|Z_r|^2dr\Big]\le K\,\mathbb P(A)\qquad (s\in[t,T],\ A\in\mathcal F^t_s),
--   $$
--
--   and let $\alpha$ satisfy $|\alpha|\le K|Z|$ on $[0,T]$. Let $J=\int Z\mathbf 1_{[t,T]}\,dB$ and $I=\int\alpha\mathbf 1_{[t,T]}\,dB$ be versions with almost surely continuous paths on $[t,T]$. Let $\mathbb P^\alpha$ be the Girsanov measure with density $\exp\big(I_T-I_t-\frac12\int_t^T\alpha^2\big)$.
--
--   Then for every $\mathbb F^t$-optional time $\sigma$ with $t\le\sigma\le T$, i.e. $\{\sigma<s\}\in\mathcal F^t_s$ for all $s$, the stopped $\mathbb P^\alpha$-martingale
--
--   $$
--   N_\sigma=J_\sigma-J_t-\int_t^\sigma Z_r\alpha_r\,dr=\int_t^\sigma Z_r\,dB^{\alpha}_r
--   $$
--
--   is $\mathbb P^\alpha$-integrable and
--
--   $$
--   \mathbb E^{\mathbb P^\alpha}\big[N_\sigma\big]=0 .
--   $$
--
--   This is the optional stopping step used throughout the paper: with $\alpha=I^h(\theta;\cdot,Z)$, $\mathbb P^\alpha=\mathbb P^{\theta,Z}$ and $dB^{\theta,Z}=dB-\alpha\,dt$. It gives $\mathbb E^{\theta,Z}\big[\int_t^\tau Z\,dB^{\theta,Z}\big]=0$ at the quitting and barrier-hitting times in (4.16)–(4.17). Those times are only optional times of the non-completed filtration, and $Z$ is only BMO, not bounded.
--
--   **Formalization Note.** $\mathbb P^\alpha$ is the platform's `girsanov`. The BMO hypothesis is in the form used by `exp_bmo_mart` and `girsanov_bmo_mean_zero`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4.2, proof of Proposition 4.2 (i), (4.16)-(4.17), p. 22 (E^{θ,Z} of the stochastic integral ∫ Z dB^{θ,Z} stopped at the quitting/hitting times vanishes); also used in Lemma 3.6 and Proposition 6.1.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem girsanov_optional_stopping_mean_zero {Ω : Type} [mΩ : MeasurableSpace Ω] {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (S : Setting Ω)
    {t : ℝ≥0} (htT : t < M.T) {Z α J I : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hαZ : ∀ r : ℝ≥0, r ≤ M.T → ∀ ω, |α r ω| ≤ K * |Z r ω|)
    (hJ : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t Z) J)
    (hJc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Icc t M.T))
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t α) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    {σ : Ω → ℝ≥0} (hσ : ∀ s, MeasurableSet[S.filt t s] {ω | σ ω < s})
    (hσb : ∀ ω, t ≤ σ ω ∧ σ ω ≤ M.T) :
    Integrable (fun ω => J (σ ω) ω - J t ω -
        ∫ r in Icc (t : ℝ) (σ ω), Z r.toNNReal ω * α r.toNNReal ω) (M.girsanov S t α I) ∧
      ∫ ω, (J (σ ω) ω - J t ω - ∫ r in Icc (t : ℝ) (σ ω), Z r.toNNReal ω * α r.toNNReal ω)
        ∂(M.girsanov S t α I) = 0 := by sorry
end DynPrincipalAgent.HJB
