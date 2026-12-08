-- Prove2me | Theorems.hex_e3.hex_e2.Thm_DynPrincipalAgent_HJB_remark_3_5_random_contract
-- name    : DynPrincipalAgent.HJB.remark_3_5_random_contract
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:43:44.362335+00:00
-- url     : https://prove2.me/theorems/e3e24609-a61e-5a8e-a43f-856ca9724ceb
-- title:
--   Remark 3.5: concatenation with the contract (3.6) started at a stopping time is admissible
-- statement:
--   This is the random version of Lemma 3.4 stated in Remark 3.5. Let Assumption 2.2 hold and $t<T$. Let $(\eta,Z)\in\mathcal A^\theta_{t,x}$, with $J$ a continuous version of $\int Z\,dB$ and continuation value $\mathcal X=\mathcal X^{\theta;t,x,\eta,Z}$ of (2.14). Let $\tau$ be an $\mathbb F^t$-stopping time with $t\le\tau\le T$, and let $\xi$ be a version of $\mathcal X_\tau$ such that the process $s\mapsto\mathbf 1_{\{\tau<s\}}\xi$ is $\mathbb F^t$-progressively measurable. Fix $n\ge1$ and assume that, almost surely,
--   $$
--   \xi=\mathcal X_\tau,\qquad \xi\le\overline L^\theta_\tau,\qquad \tau+\varepsilon_n\le T,\quad\text{where }\ \varepsilon_n:=\frac{\overline L^\theta_\tau-\xi}{n}.
--   $$
--   Then the concatenated contract
--   $$
--   (\tilde\eta,\tilde Z):=(\eta,Z)\,\mathbf 1_{[t,\tau]}+\big(\eta^{\theta;\tau,\mathcal X_\tau},0\big)\,\mathbf 1_{(\tau,T]}
--   $$
--   belongs to $\mathcal A^\theta_{t,x}$. Here $\eta^{\theta;\tau,\mathcal X_\tau}=\eta^n$ is the deterministic contract (3.6) of Lemma 3.4, started at time $\tau$ from $\mathcal X_\tau$:
--   $$
--   \eta^n_s=I^f\big(\theta;s,f(\theta;s,C_0)-n\big)\mathbf 1_{[\tau,\tau+\varepsilon_n)}(s)+C_0\mathbf 1_{[\tau+\varepsilon_n,T]}(s).
--   $$
--   Moreover, the stopped integral $J'_s=J_{\tau\wedge((s\vee t)\wedge T)}-J_t$ is a continuous version of $\int\tilde Z\,dB$.
--
--   Remark 3.5 is the device used throughout the paper to continue an arbitrary admissible contract after a stopping time by the explicit contract (3.6). It appears in the contract (4.13) of Lemma 4.7, in (4.15) in the proof of Proposition 4.2 (i), and in the quitting sequences of Section 5.
--
--   **Formalization Note.** The switch happens at $\{s\le\tau\}$ instead of $[t,\tau)$. This is a single-time change and does not affect any integral. Beyond $T$ the payment is set to $C_0$, which is irrelevant on $[t,T]$. The starting value enters through a version $\xi$ of $\mathcal X_\tau$ for which $\mathbf 1_{\{\tau<s\}}\xi$ is progressive; the filtration is not completed, so this measurability must be supplied explicitly.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, p. 14, Remark 3.5 (random version of Lemma 3.4, construction (3.6)).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem remark_3_5_random_contract {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T) {ξ : Ω → ℝ}
    (hξ : ∀ i, StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
      (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0))
    (n : ℕ) (hn : 0 < n)
    (hε : ∀ᵐ ω ∂S.P, M.fwd θ t x η Z J (τ ω) ω = ξ ω ∧ ξ ω ≤ M.Lbar θ (τ ω) ∧
      (τ ω : ℝ) + (M.Lbar θ (τ ω) - ξ ω) / n ≤ M.T) :
    ∃ J', M.InAWith S θ t x
        (fun s ω => if s ≤ τ ω then η s ω else
          if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
        (fun s ω => if s ≤ τ ω then Z s ω else 0) J' ∧
      ∀ᵐ ω ∂S.P, ∀ s, J' s ω = J (min (τ ω) (min (max s t) M.T)) ω - J t ω := by sorry
end DynPrincipalAgent.HJB
