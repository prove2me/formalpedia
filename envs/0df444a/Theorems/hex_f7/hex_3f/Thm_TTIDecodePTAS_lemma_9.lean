-- Prove2me | Theorems.hex_f7.hex_3f.Thm_TTIDecodePTAS_lemma_9
-- name    : TTIDecodePTAS.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:57.568432+00:00
-- url     : https://prove2.me/theorems/f73fbb49-9a9b-5ece-97b1-53f64bd824ff
-- title:
--   Lemma 9 — $\sum_{\ell}t(\ell,e)\le2|e|$
-- statement:
--   Let $L=s_0 2^{i_0}$ and fix the line offsets $(c,d)$. The lines are the $2^{i_0}$ vertical lines $x=c+js_0$ and the $2^{i_0}$ horizontal lines $y=d+js_0$, and $t(\ell,e)=|\operatorname{supp}e\cap\ell|$. For every error $e$,
--
--   $$\sum_{\text{line }\ell}t(\ell,e)\le2|e|.\qquad(6)$$
--
--   Each qubit lies on at most one vertical and one horizontal line. The bound converts the per-line patching and rerouting costs of the Structure Theorem into a bound in terms of $|e_0|$.
--
--   Differences from the source:
--   - generalization: L and s₀ powers of two → L = s₀·2^{i₀} with any s₀; reason: the printed case is an instance
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Lemma 9, Eq. (6), p. 13 (PDF 13)

import Mathlib
import Definitions.hex_7c.hex_c0.Def_TTIDecodePTAS_Dissection

namespace TTIDecodePTAS

open Finset

/-- **Lemma 9** (p. 13). For every error `e`, `Σ_{line ℓ} t(ℓ, e) ≤ 2|e|`, the sum running over the
`2^{i₀}` vertical lines `x = c + j s₀` and the `2^{i₀}` horizontal lines `y = d + j s₀`
(`L = s₀ 2^{i₀}`). -/
theorem lemma_9 (q s0 i0 L c d : ℕ) [NeZero L] (hL : L = s0 * 2 ^ i0) (e : Err L q) :
    ∑ vert : Bool, ∑ j ∈ range (2 ^ i0), tLine s0 c d vert j e ≤ 2 * weight e := by sorry

end TTIDecodePTAS
