-- Prove2me | Theorems.hex_db.hex_c9.Thm_GPhNGIDiffusion_EMError_lemma_A_2_lipschitz
-- name    : GPhNGIDiffusion.EMError.lemma_A_2_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:50:19.908667+00:00
-- url     : https://prove2.me/theorems/dbc9121b-1341-5c4c-a4fa-3d286d86f677
-- title:
--   Lemma A.2 (gradient bound): $|\tilde P_\eta f(x)-\tilde P_\eta f(y)|\le\|f\|_\infty(1+C_{\mathrm{op}}\eta)\|\sigma^{-1}\|^2_{\mathrm{op}}\|\sigma\|_{\mathrm{op}}\eta^{-1/2}d^{1/2}|x-y|$
-- statement:
--   This is the gradient estimate of Lemma A.2, in Lipschitz form.
--
--   Let $\tilde P_\eta$ be the one-step transition of the Euler–Maruyama chain (1.2) with step $\eta>0$, so that $\tilde P_\eta f(x)=\mathbb E f\big(x+g(x)\eta+\sqrt\eta\,\sigma\xi\big)$ with $\xi$ a standard Gaussian vector in $\mathbb R^d$. Let $C_{\mathrm{op}}=\|R\|_{\mathrm{op}}+\|(R-\alpha I)pe'\|_{\mathrm{op}}$ as in (1.8). For every bounded measurable $f:\mathbb R^d\to\mathbb R$, every $K$ with $|f|\le K$ almost everywhere, and all $x,y\in\mathbb R^d$,
--
--   $$
--   |\tilde P_\eta f(x)-\tilde P_\eta f(y)|\le K(1+C_{\mathrm{op}}\eta)\,\|\sigma^{-1}\|_{\mathrm{op}}^2\,\|\sigma\|_{\mathrm{op}}\,\eta^{-1/2}d^{1/2}\,|x-y|.
--   $$
--
--   This bound implies the strong Feller property of the chain (part 2 of Lemma A.2), which is used for uniqueness of the invariant measure in Proposition 2.1.
--
--   **Formalization Note** The paper states the bound as $\|\nabla\tilde P_\eta f\|_\infty\le\|f\|_\infty(\cdots)$. The drift $g$ is not differentiable on $\{e'x=0\}$, so the bound is stated in the equivalent Lipschitz form, with $\|f\|_\infty$ the essential supremum: the bound holds for every $K$ with $|f|\le K$ Lebesgue-almost everywhere.
-- source:
--   Jin, Pang, Xu & Xu, An Approximation to the Invariant Measure of the Limiting Diffusion of G/Ph/n+GI Queues in the Halfin-Whitt Regime and Related Asymptotics, arXiv:2209.07361v1, p. 24, Lemma A.2 (gradient bound); proof p. 27, part (i)

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_3e.hex_4c.Def_GPhNGIDiffusion_EMError_EulerMaruyama

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.EMError

theorem lemma_A_2_lipschitz {d : ℕ} (M : Model d) (η : ℝ) (hη : 0 < η) :
    ∀ (f : EthierKurtz.SDEState d → ℝ) (K : ℝ), Measurable f → (∃ K' : ℝ, ∀ x, |f x| ≤ K') →
      (∀ᵐ x ∂volume, |f x| ≤ K) → ∀ x y,
        |emOp M.drift M.σ η f x - emOp M.drift M.σ η f y| ≤
          K * (1 + M.Cop * η) * opNorm M.σ⁻¹ ^ 2 * opNorm M.σ * η ^ (-(1 / 2 : ℝ))
            * Real.sqrt d * ‖x - y‖ := by sorry

end GPhNGIDiffusion.EMError
