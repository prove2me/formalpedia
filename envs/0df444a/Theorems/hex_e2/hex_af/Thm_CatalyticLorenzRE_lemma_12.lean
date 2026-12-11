-- Prove2me | Theorems.hex_e2.hex_af.Thm_CatalyticLorenzRE_lemma_12
-- name    : CatalyticLorenzRE.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:49.365069+00:00
-- url     : https://prove2.me/theorems/e2afb847-f6a2-5e2b-bb09-c6574f26f4c1
-- title:
--   Lemma 12 — ‖h_(p,q) − h_(p̃,q)‖∞ ⩽ ‖p − p̃‖₁
-- statement:
--   **Lemma 12.** For probability vectors $p,\tilde p,q\in\mathrm{Prob}(n)$ (any $n$, no support condition), $\sup_{\gamma\ge0}|h_{(p,q)}(\gamma)-h_{(\tilde p,q)}(\gamma)|\le\sum_x|p_x-\tilde p_x|$, where $h_{(p,q)}(\gamma)=\sum_x(p_x-\gamma q_x)_+$.
--
--   Differences from the source:
--   - encoding: ‖f‖∞ = sup_{γ⩾0} |f(γ)| (9) → `supNorm f = ⨆ γ : Ici 0, |f γ|` (real supremum); reason: every function it is applied to here is bounded (curves take values in [0,1]), so the real supremum is the paper's
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Lemma 12, p. 12

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Lemma 12** (arXiv:2607.01712v4, Lemma 12 and (B.1), p. 12). For `p, p̃, q ∈ Prob(n)`,
`‖h_{(p,q)} - h_{(p̃,q)}‖∞ ⩽ ‖p - p̃‖₁`. -/
theorem lemma_12 (n : ℕ) (p p' q : Fin n → ℝ) (hp : IsProb p) (hp' : IsProb p') (hq : IsProb q) :
    supNorm (fun γ => (CPair.mk n p q).curve γ - (CPair.mk n p' q).curve γ) ≤
      ∑ x, |p x - p' x| := by sorry

end CatalyticLorenzRE
