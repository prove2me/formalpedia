-- Prove2me | Theorems.hex_ff.hex_20.Thm_DeliberationMatching_lemma_5_11
-- name    : DeliberationMatching.lemma_5_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:55.858705+00:00
-- url     : https://prove2.me/theorems/ff20a3db-c3ad-5028-84f9-de037c9ae60e
-- title:
--   Lemma 5.11 — $f(AC)=1-\lambda^*$ gives $|AC|+W_{AC}=1/2$; $f(CB)=\lambda^*$ gives $|BC|+W_{BC}=1/2$
-- statement:
--   With $(\lambda^*,w^*)$ and normalized masses as in Lemma 5.10: $f(AC)=1-\lambda^*$ implies $|AC|+W_{AC}=1/2$, and $f(CB)=\lambda^*$ implies $|BC|+W_{BC}=1/2$, where $|BC|=1-c$ and $W_{BC}=|M_{CB}|-W_{CB}=\min(c,1-c)-V$.
--
--   Differences from the source:
--   - encoding: |AC|, |CB|, W_AC, W_CB of an instance with f(AC) = (|AC| + w W_AC)/(1 + w|M_AC|) → normalized reals a, c ∈ [0, 1] and W ∈ [0, min(a, 1 − a)], V ∈ [0, min(c, 1 − c)] with the same formula; reason: Appendix A.1 normalizes n = 1; every maximum matching has |M| = min(a, 1 − a) and 0 ≤ W ≤ |M|, which is all the lemma uses
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Lemma 5.11, p. 20 (PDF 22); proof in Appendix A

import Mathlib
import Definitions.hex_91.hex_bd.Def_DeliberationMatching_OptimalParameters

set_option autoImplicit false

namespace DeliberationMatching

/-- **Lemma 5.11** (arXiv:2511.00986v2, p. 20; proved in Appendix A), in normalized masses: with
`(λ*, w*)`, `f(AC) = 1 − λ*` gives `|AC| + W_AC = 1/2`, and `f(CB) = λ*` gives
`|BC| + W_BC = 1/2`, where `|BC| = 1 − c` and `W_BC = |M_CB| − W_CB = min(c, 1 − c) − V`. -/
theorem lemma_5_11 :
    (∀ a W : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ W → W ≤ min a (1 - a) →
      (a + wStar * W) / (1 + wStar * min a (1 - a)) = 1 - lamStar → a + W = 1 / 2) ∧
    (∀ c V : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ V → V ≤ min c (1 - c) →
      (c + wStar * V) / (1 + wStar * min c (1 - c)) = lamStar →
        (1 - c) + (min c (1 - c) - V) = 1 / 2) := by sorry

end DeliberationMatching
