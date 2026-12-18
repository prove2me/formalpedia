-- Prove2me | Theorems.hex_e7.hex_7b.Thm_RiskBasedADL_shortfall_bankruptcy_price_form
-- name    : RiskBasedADL.shortfall_bankruptcy_price_form
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:53.393551+00:00
-- url     : https://prove2.me/theorems/e77be34f-361b-54b2-9b04-dbcd480ec882
-- title:
--   Lemma A.13 — the shortfall is $(q_i-x_i)(p-p^{(z)}_i(x_i))_+$
-- statement:
--   Under the standing Assumptions 2.1–2.2, fix $i$ and $x_i\in[0,q_i]$. For every $p\in\mathbb R$:
--   - if $x_i<q_i$, then $\sigma_i(x_i,p)=(q_i-x_i)(p-p^{(z)}_i(x_i))_+$ with $p^{(z)}_i(x_i)=(q_ip^{(e)}_i+m_i-x_ip_\tau)/(q_i-x_i)$;
--   - if $x_i=q_i$, then $\sigma_i(q_i,p)=0$, which is the formula under the convention $p^{(z)}_i(q_i)=+\infty$.
--
--   Differences from the source:
--   - encoding: one formula with the convention p^(z)_i(qᵢ) = +∞ → two cases: xᵢ < qᵢ with the finite formula, and σᵢ(qᵢ, p) = 0; reason: (p − ∞)₊ = 0, so the convention gives exactly the second case
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Lemma A.13, p. 51

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_48.hex_26.Def_RiskBasedADL_TailFunctions

namespace RiskBasedADL

/-- **Lemma A.13** (arXiv:2603.15963v2, Lemma A.13, p. 51). Fix `i` and `xᵢ ∈ [0, qᵢ]`. For every price `p ∈ ℝ`,
`σᵢ(xᵢ, p) = (qᵢ − xᵢ)(p − p^(z)_i(xᵢ))₊`, where for `xᵢ < qᵢ`
`p^(z)_i(xᵢ) = (qᵢ p^(e)_i + mᵢ − xᵢ pτ)/(qᵢ − xᵢ)`, with the convention `p^(z)_i(qᵢ) = +∞`.

**Formalization Note** The convention `p^(z)_i(qᵢ) = +∞` makes the right-hand side `0 · 0 = 0` at
`xᵢ = qᵢ`; the two cases are stated separately (`pzR` is the finite formula). Assumptions 2.1–2.2
are the standing assumptions of Section 2. -/
theorem shortfall_bankruptcy_price_form {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22) :
    ∀ i, ∀ x ∈ Set.Icc 0 (M.q i), ∀ p : ℝ,
      (x < M.q i → M.shortfall i x p = (M.q i - x) * max (p - M.pzR i x) 0) ∧
      (x = M.q i → M.shortfall i x p = 0) := by sorry

end RiskBasedADL
