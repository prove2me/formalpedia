-- Prove2me | Theorems.hex_e4.hex_08.Thm_DynPrincipalAgent_HJB_remark_3_5_uniform
-- name    : DynPrincipalAgent.HJB.remark_3_5_uniform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:23:07.919157+00:00
-- url     : https://prove2.me/theorems/e40809ea-ec1e-515d-ae8d-2ee43a2c6798
-- title:
--   Remark 3.5: a uniform restart contract on $[\tau,T]$ for $\tau\le T-\delta$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold and fix $\delta>0$. Recall the deterministic contract (3.6) of Lemma 3.4, restarted at time $\tau$ from the value $X$:
--   $$\eta^n_s=I^f\big(\theta;s,f(\theta;s,C_0)-n\big)\mathbf 1_{[\tau,\tau+\varepsilon_n)}(s)+C_0\mathbf 1_{[\tau+\varepsilon_n,T]}(s),\qquad \varepsilon_n=\frac{\overline L^\theta_\tau-X}{n}.$$
--   There are an integer $n\ge1$ and a constant $K$ such that, for every type $\theta$, every time $0\le\tau\le T-\delta$, and every value $X$ with $\underline L^\theta_\tau\le X\le\overline L^\theta_\tau$:
--   1. the switching time is admissible: $\tau+\varepsilon_n<T$;
--   2. the contract is uniformly bounded: $-K\le\eta^n_s\le C_0$ for all $s\in[\tau,T]$;
--   3. the contract delivers the promised utility $X$ with zero sensitivity:
--   $$\int_\tau^Tf(\theta;s,\eta^n_s)\,ds=X,$$
--   so the forward process with $Z=0$ started from $(\tau,X)$ ends at $\mathcal X_T=0$.
--
--   This is the deterministic content of Remark 3.5, the random version of Lemma 3.4. Because $n$ and $K$ do not depend on $(\theta,\tau,X)$, one may restart at a stopping time $\tau\le T-\delta$ from a random value $X_\tau\in[\underline L^\theta_\tau,\overline L^\theta_\tau]$ with the contract $\eta^{\theta;\tau,X_\tau}$ and still obtain a uniformly bounded admissible payment.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Remark 3.5, p. 14 ("since T − τ ≥ T − T_δ = δ, then from the construction (3.6) we can easily see that η^{θ;τ,X_τ} is uniformly bounded"), with the construction (3.6) of Lemma 3.4, p. 13.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem remark_3_5_uniform {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) (h31 : M.A31) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ K : ℝ, 0 < n ∧ ∀ (θ : Θ) (τ : ℝ≥0) (X : ℝ), (τ : ℝ) ≤ M.T - δ →
      M.Lund θ τ ≤ X → X ≤ M.Lbar θ τ →
      (τ : ℝ) + (M.Lbar θ τ - X) / n < M.T ∧
      (∀ s : ℝ, (τ : ℝ) ≤ s → s ≤ M.T → -K ≤ M.eta36 θ τ X n s ∧ M.eta36 θ τ X n s ≤ M.C₀) ∧
      ∫ s in Icc (τ : ℝ) M.T, M.f θ s (M.eta36 θ τ X n s) = X := by sorry
end DynPrincipalAgent.HJB
