-- Prove2me | Theorems.hex_e0.hex_1a.Thm_CasiniHuerta_Current_conservation_iff_ode
-- name    : CasiniHuerta.Current.conservation_iff_ode
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:33:06.792149+00:00
-- url     : https://prove2.me/theorems/e01a40ae-fc5e-40ae-9221-4f24130e74ce
-- title:
--   Eq. (16) — conservation of the bi-current is the equation $(G-F)' = -(D-1)(2F-G)/l$
-- statement:
--   Let $D\ge2$, let $F, G$ be differentiable on $(0,\infty)$ and let $J$ be the bi-current (15).
--
--   1. $J$ is conserved, $\partial_\mu J^{\mu\nu}(s) = 0$ for every space-like separation $s$ and every $\nu$ (14), if and only if for every $l>0$
--   $$(G-F)'(l) = -\frac{(D-1)\,(2F(l)-G(l))}{l}. \qquad (16)$$
--   2. In particular, for an extensive conformal theory, where $F\equiv f$ and $G\equiv g$ are constant on $(0,\infty)$, (16) forces $g = 2f$, in any dimension.
--
--   Equation (16) is the first of the two constraints from which the C-theorem (20) follows.
--
--   Differences from the source:
--   - generalization: the conservation of J^{μν} leads to (16) → (14) holds if and only if (16) holds; reason: the converse is added; the forward implication is the paper's claim
--   - encoding: F, G differentiated freely → F and G differentiable at every l > 0; reason: the derivatives in (14) and (16) are otherwise undefined; this only excludes cases where the statement has no meaning
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 4 (PDF 4), Eq. (16) and the following sentence

import Mathlib
import Definitions.hex_16.hex_bc.Def_CasiniHuerta_Current_biCurrent
import Definitions.hex_cc.hex_d1.Def_CasiniHuerta_Current_cFunction

namespace CasiniHuerta.Current

/-- arXiv:0812.1773v2, Eq. (16), p. 4 (PDF 4). Let `D ≥ 2` and `F, G` differentiable on `(0, ∞)`.
1. The bi-current (15) is conserved, `∂_μ J^{μν} = 0` (14) at every space-like separation, if and
   only if `(G - F)' = -(D - 1)(2F - G)/l` on `(0, ∞)` (16).
2. If `F` and `G` are constant on `(0, ∞)`, `F = f`, `G = g` (an extensive conformal theory), and
   satisfy (16), then `g = 2f`, in any dimension. -/
theorem conservation_iff_ode (D : ℕ) (hD : 2 ≤ D) (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l) :
    (IsConserved D F G ↔ ConservationODE D F G) ∧
    (∀ f g : ℝ, (∀ l : ℝ, 0 < l → F l = f) → (∀ l : ℝ, 0 < l → G l = g) →
      ConservationODE D F G → g = 2 * f) := by sorry

end CasiniHuerta.Current
