-- Prove2me | Theorems.hex_ef.hex_4f.Thm_GPhNGIDiffusion_OccupationCLT_drift_lipschitz
-- name    : GPhNGIDiffusion.OccupationCLT.drift_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:41:59.798727+00:00
-- url     : https://prove2.me/theorems/ef4fdd02-60f8-56c8-9c63-ff4ed594db0b
-- title:
--   $g$ and $g_\varepsilon$ are $C_{\rm op}$-Lipschitz
-- statement:
--   Let $g(x)=-\beta p-Rx+(R-\alpha I)p\,(e'x)^+$ be the drift of the limiting diffusion (1.1) and, for $0<\varepsilon<1$, let $g_\varepsilon(x)=-\beta p-Rx+\rho_\varepsilon(e'x)(R-\alpha I)p$ be the mollified drift (3.3). With
--   $$
--   C_{\rm op}=\|R\|_{\rm op}+\|(R-\alpha I)pe'\|_{\rm op}
--   $$
--   as in (1.8), for all $x,y\in\mathbb R^d$ and $\varepsilon\in(0,1)$,
--   $$
--   |g(x)-g(y)|\le C_{\rm op}|x-y|,\qquad |g_\varepsilon(x)-g_\varepsilon(y)|\le C_{\rm op}|x-y| .
--   $$
--
--   The Lipschitz property of the drift, uniform in $\varepsilon$, is what makes (1.1) and (3.3) well posed pathwise and is the input for the pathwise comparison and adaptedness arguments of Section 3; for $g_\varepsilon$ it is the integrated form of the derivative bound (3.8).
--
--   **Formalization Note** The Lipschitz constant is the nonnegative real `M.Cop.toNNReal`.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1, p. 3 (drift g of (1.1)), p. 13 (3.3), p. 14 (3.8); C_op from (1.8).

import Mathlib
import Definitions.hex_71.hex_b3.Def_GPhNGIDiffusion_OccupationCLT_Mollified

namespace GPhNGIDiffusion.OccupationCLT

/-- The drift `g` of (1.1) and the mollified drifts `g_ε` of (3.3), `ε ∈ (0, 1)`, are globally
Lipschitz with constant `C_op = ‖R‖_op + ‖(R − αI)pe′‖_op` of (1.8) (cf. (3.8), p. 14). -/
theorem drift_lipschitz {d : ℕ} (M : Model d) :
    LipschitzWith M.Cop.toNNReal M.g ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, LipschitzWith M.Cop.toNNReal (M.gEps ε) := by sorry

end GPhNGIDiffusion.OccupationCLT
