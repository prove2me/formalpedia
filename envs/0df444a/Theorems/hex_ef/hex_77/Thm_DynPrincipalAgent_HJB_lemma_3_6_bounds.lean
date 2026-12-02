-- Prove2me | Theorems.hex_ef.hex_77.Thm_DynPrincipalAgent_HJB_lemma_3_6_bounds
-- name    : DynPrincipalAgent.HJB.lemma_3_6_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:13:34.784408+00:00
-- url     : https://prove2.me/theorems/ef77ab65-4762-5e56-a312-87b80921027e
-- title:
--   Lemma 3.6: $V^P_0$ and $u_0$ are bounded, $u_0(T)=-c^P_T$
-- statement:
--   Let Assumption 3.1 hold (which includes Assumptions 2.2 and 2.7), and recall the principal's value $V^P_0(\theta;t)$ of the self-enforcing problem (3.6) and the value of a new hire (3.7),
--   $$u_0(t)=\sup_{\tilde\theta\in\Theta}V^P_0(\tilde\theta;t)-c^P_t .$$
--   There is a constant $C>0$, depending only on $T$, $C_0$ and $\Lambda_0$, such that the following hold.
--
--   1. For every $t\in[0,T]$ and every type $\theta$, $\;|V^P_0(\theta;t)|\le C$.
--   2. For every $t\in[0,T]$, the family $\{V^P_0(\theta;t)\}_{\theta\in\Theta}$ is bounded above.
--   3. $u_0$ is bounded on $[0,T]$.
--   4. At the horizon, $u_0(T)=-c^P_T$.
--
--   These are the boundedness and terminal-value parts of Lemma 3.6; the remaining part of that lemma is the uniform continuity of $u_0$ with modulus $C\sqrt{\rho(\delta)}$. They make the new-hire value $u_0$ a well-defined bounded terminal-continuation function for the principal's problems with quitting (3.9) and (4.5).
--
--   **Formalization Note** At $t=T$ every reward recorded in `valSet0` is an integral over the degenerate interval $[T,T]$, hence $0$, so $V^P_0(\theta;T)=0$. For $t<T$ the bound comes from `V0P_bound`, $|V^P_0(\theta;t)|\le C\sqrt{(T-t)(\overline L^\theta_t-R^\theta_t+T-t-R^\theta_t)}$, together with $R^\theta_t\ge-\Lambda_0$ and $\overline L^\theta_t\le0$. The supremum over types is `iSup`; an empty type space gives $0$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 3.6, p. 15 ("u0 is bounded and uniformly continuous ... u0(T) = −c^P_T"), and its proof in the Appendix, p. 42 ("|V^P_0(θ;t)| ≤ C√(T−t)[L̄^θ_t − R^θ_t + T − t − R^θ_t]^{1/2}. This implies u0 is bounded"); u0 from (3.7).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem lemma_3_6_bounds (T : ℝ≥0) (C₀ Λ₀ Λ₁ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ),
      M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.Λ₁ = Λ₁ → M.Standing →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω),
      (∀ t ∈ Icc (0 : ℝ) M.T, ∀ θ : Θ, |M.V0P S θ t| ≤ C) ∧
      (∀ t ∈ Icc (0 : ℝ) M.T, BddAbove (Set.range fun θ : Θ => M.V0P S θ t)) ∧
      (∃ K : ℝ, ∀ t ∈ Icc (0 : ℝ) M.T, |M.u0bar S t| ≤ K) ∧
      M.u0bar S M.T = -M.cP M.T := by sorry
end DynPrincipalAgent.HJB
