-- Prove2me | Theorems.hex_df.hex_41.Thm_MFIrrev_Equilibrium_stationary_cdf_family
-- name    : MFIrrev.Equilibrium.stationary_cdf_family
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:44:13.829052+00:00
-- url     : https://prove2.me/theorems/df416564-8824-59fa-b243-da00de7b4f0d
-- title:
--   Nondecreasing solutions of (4.26) for all barriers, with integrated tails continuous in the barriers
-- statement:
--   Assume $\delta>0$, $\sigma_1,\sigma_2>0$, $0<p_1,p_2<1$, and that $\bar\phi(\theta)=\phi_1(\theta)\phi_2(\theta)-p_1p_2$ of (4.29) has no root in $[-1,0)$.
--
--   Then there is a family $\Pi_a$, indexed by barriers $a=(a_1,a_2)\in(0,\infty)^2$ with $b_j=\ln a_j$, of nondecreasing solutions of the stationary problem (4.26):
--
--   1. $\Pi_a(\cdot,j)$ is nondecreasing, and $\Pi_a(z,j)=0$ for $z<b_j$;
--   2. $\Pi_a(\cdot,j)$ is continuous, $C^1$ on $\mathbb R\setminus\{b_j\}$ and $C^2$ on $\mathbb R\setminus\{b_1,b_2\}$;
--   3. $\tfrac12\sigma_j^2\Pi_a''(z,j)+(\delta+\tfrac12\sigma_j^2)\Pi_a'(z,j)+\sum_kP_{kj}\Pi_a(z,k)=0$ for $z>b_j$, $z\notin\{b_1,b_2\}$;
--   4. $\Pi_a(z,j)\to\pi_j$ as $z\to\infty$.
--
--   Moreover, the integrated tails are finite and depend continuously on the barriers: for $j=1,2$, $y\mapsto\pi_j-\Pi_a(\ln y,j)$ is integrable on $(0,\infty)$, and
--
--   $$a\longmapsto\int_0^\infty\big(\pi_j-\Pi_a(\ln y,j)\big)\,dy$$
--
--   is continuous on $(0,\infty)^2$.
--
--   For $a_1<a_2$, $\Pi_a$ is the function (4.32) built from the roots $\theta_1<\theta_2<0$ of (4.29) and the solution of (4.31). For $a_1>a_2$ it is built in the same way with the regimes exchanged, which the source calls completely analogous. The integrals are the stationary regime-wise means of Corollary 4.7, and their continuity in $a$ is Step 2 of the proof of Theorem 4.1. Finiteness uses that the largest negative root satisfies $\theta_2<-1$.
--
--   **Formalization Note** The coupling term is $\sum_kP_{kj}\Pi(z,k)$, the forward equation; see the mission discussion on the index order in (4.26). Regime index `0` is the paper's regime 1.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Section 4.2 (4.26)–(4.32), (4.20) and the remark following it, Corollary 4.7 (p. 22), proof of Theorem 4.1 Step 2 (p. 23)

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem stationary_cdf_family (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hθ : ∀ θ : ℝ, -1 ≤ θ → θ < 0 → phiBar m θ ≠ 0) :
    ∃ G : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ,
      (∀ a : Fin 2 → ℝ, (∀ j, 0 < a j) →
        (∀ j, Monotone fun z => G a z j) ∧
        (∀ j, ∀ z, z < Real.log (a j) → G a z j = 0) ∧
        (∀ j, Continuous fun z => G a z j) ∧
        (∀ j, ContDiffOn ℝ 1 (fun z => G a z j) {Real.log (a j)}ᶜ) ∧
        (∀ j, ContDiffOn ℝ 2 (fun z => G a z j) {Real.log (a 0), Real.log (a 1)}ᶜ) ∧
        (∀ j, ∀ z, Real.log (a j) < z → z ≠ Real.log (a 0) → z ≠ Real.log (a 1) →
          m.σ j ^ 2 / 2 * deriv (deriv fun y => G a y j) z
            + (m.δ + m.σ j ^ 2 / 2) * deriv (fun y => G a y j) z
            + ∑ k, genMat m k j * G a z k = 0) ∧
        (∀ j, Tendsto (fun z => G a z j) atTop (𝓝 (piStat m j))) ∧
        (∀ j, IntegrableOn (fun y => piStat m j - G a (Real.log y) j) (Ioi 0))) ∧
      ∀ j : Fin 2, ContinuousOn (fun a => ∫ y in Ioi 0, (piStat m j - G a (Real.log y) j))
        {a : Fin 2 → ℝ | ∀ k, 0 < a k} := by sorry
end MFIrrev.Equilibrium
