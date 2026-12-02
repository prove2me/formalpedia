-- Prove2me | Theorems.hex_ff.hex_83.Thm_GMCPBandit_Regret_regret_round_majorant
-- name    : GMCPBandit.Regret.regret_round_majorant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:56:13.095158+00:00
-- url     : https://prove2.me/theorems/ff83ab6a-b6fb-5cb3-9b28-b32ad70da056
-- title:
--   Per-round regret majorant: exploration, inaccurate first level, and margin events
-- statement:
--   Assume A.1, A.3 and A.5 with $|\mathcal K|\ge2$, let the G-MCP-Bandit run with parameters $\theta=(t_0,h,\lambda_{1,0},\lambda_{2,0},a)$, $a>0$, a 2sWL selection rule and a tie-breaking rule, and fix a sample path on which all covariates lie in $\mathcal X$ and all rewards in $[-R_{\max},R_{\max}]$. Write $x=X_{t+1}$, $m_k=\mu(x^\top\beta_k)$, $\Delta_{ij}=m_i-m_j$, and
--   $$
--   E_k(t)=\|\beta^{\rm whole}_k(t)-\beta_k\|_1,\qquad L=R_{\max}\,e^{2\sigma'x_{\max}b}\,\sigma'x_{\max},\qquad \sigma'=\max\{\sigma,\sigma_2\}.
--   $$
--   Suppose $\lambda_2(t)\ge0$. Then the regret of round $t+1$ satisfies
--   $$
--   \max_k m_k-m_{\pi_{t+1}}\ \le\ 2R_{\max}\,\mathbf 1\{\mathcal D_{t+1}=1\}+2R_{\max}\,\mathbf 1\Big\{\exists j:\ \big|\mu(x^\top\beta^{\rm random}_j(t))-m_j\big|>\tfrac h4\Big\}+\sum_{i\in\mathcal K_o}\sum_{j\in\mathcal K_o}\Delta_{ij}\,\mathbf 1\big\{0<\Delta_{ij}\le L\,(E_i(t)+E_j(t))\big\}.
--   $$
--
--   This is the per-round decomposition behind the proof of Theorem 1, combining (EC.36)–(EC.41). Forced-exploration rounds and rounds whose first-level (random-sample) predictions are not $h/4$-accurate cost at most $2R_{\max}$ each. In the remaining rounds the shortlist contains the optimal decision and no suboptimal decision of $\mathcal K_s$, and the regret is charged to the margin event between two decisions of $\mathcal K_o$ whose gap is smaller than the whole-sample prediction errors. Taking expectations, A.2 turns the last term into $C R_{\max}L^2\,\mathbb E[(E_i+E_j)^2]$, which is summable to $O(\log T)$.
--
--   **Formalization Note** The Lipschitz constant $L$ comes from Lemma EC.10 (statement 1) applied with $\sigma'=\max\{\sigma,\sigma_2\}$, which bounds both $|f'|$ and $f''$ on $|\eta|\le bx_{\max}$, together with $\|\beta^{\rm whole}_k-\beta_k\|_1\le2b$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec12–ec14, proof of Theorem 1, (EC.36)–(EC.41); Lemma EC.10 (p. ec20); Algorithm box (p. 14)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

open Classical in
/-- **Per-round regret decomposition** (proof of Theorem 1, pp. ec12–ec14, (EC.36)–(EC.41)).
The regret of round `t+1` is at most `2R_max` on exploration rounds, at most `2R_max` when some
random-sample prediction at `X_{t+1}` is off by more than `h/4`, and otherwise at most
`∑_{i,j ∈ 𝒦_o} Δ_{ij} 1{0 < Δ_{ij} ≤ L(‖β^whole_i(t) − β_i‖₁ + ‖β^whole_j(t) − β_j‖₁)}` with
`Δ_{ij} = μ(X_{t+1}ᵀβ_i) − μ(X_{t+1}ᵀβ_j)` and `L = R_max e^{2σ'x_max b} σ' x_max`, `σ' = max σ σ₂`. -/
theorem regret_round_majorant {Ω : Type*} {d K : ℕ} [NeZero K] (hK : 2 ≤ K) (𝒳 : Set (Fin d → ℝ))
    (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ)
    (xmax s Rmax βmin b h pstar σ σ2 σ3 : ℝ) (Ko Ks : Finset (Fin K))
    (hglm : IsGLMFamily ν g Rmax) (hA1 : A1 𝒳 β xmax s Rmax βmin b)
    (hA3 : A3 𝒳 PX ν g β Ko Ks h pstar) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (hθh : θ.h = h) (ha : 0 < θ.a)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (hdom : ∀ s, 1 ≤ s → X s ω ∈ 𝒳) (hrew : ∀ s, 1 ≤ s → ∀ k, |R s ω k| ≤ Rmax)
    (t : ℕ) (hlam : 0 ≤ lam2 θ.lam20 d t) :
    (⨆ k, meanFn ν g (X (t + 1) ω ⬝ᵥ β k)) -
        meanFn ν g (X (t + 1) ω ⬝ᵥ β (arm ν g sel tb θ X R V A ω (t + 1))) ≤
      2 * Rmax * (if explore θ.t0 (fun s => V s ω) (t + 1) then 1 else 0) +
      2 * Rmax * (if ∃ j : Fin K, h / 4 <
          |meanFn ν g (X (t + 1) ω ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A j t ω) -
            meanFn ν g (X (t + 1) ω ⬝ᵥ β j)| then 1 else 0) +
      ∑ i ∈ Ko, ∑ j ∈ Ko,
        (meanFn ν g (X (t + 1) ω ⬝ᵥ β i) - meanFn ν g (X (t + 1) ω ⬝ᵥ β j)) *
          (if 0 < meanFn ν g (X (t + 1) ω ⬝ᵥ β i) - meanFn ν g (X (t + 1) ω ⬝ᵥ β j) ∧
            meanFn ν g (X (t + 1) ω ⬝ᵥ β i) - meanFn ν g (X (t + 1) ω ⬝ᵥ β j) ≤
              Rmax * Real.exp (2 * max σ σ2 * xmax * b) * max σ σ2 * xmax *
                l1 (betaWhole ν g sel tb θ X R V A i t ω - β i) +
              Rmax * Real.exp (2 * max σ σ2 * xmax * b) * max σ σ2 * xmax *
                l1 (betaWhole ν g sel tb θ X R V A j t ω - β j) then 1 else 0) := by sorry

end GMCPBandit.Regret
