-- Prove2me | Theorems.hex_df.hex_c8.Thm_ContiguousCake597_Approximate_restricted_reduces_general
-- name    : ContiguousCake597.Approximate.restricted_reduces_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:25:46.90028+00:00
-- url     : https://prove2.me/theorems/dfc8d506-5b94-4a47-8618-7ba3182c3194
-- title:
--   Restricted instances reduce to general instances
-- statement:
--   For every precision mode $m$, the restricted cake-cutting search problem $\mathcal C_{m,\mathrm{restricted}}$ reduces to the general problem $\mathcal C_{m,\mathrm{general}}$ by a polynomial-time search reduction:
--   $$\mathcal C_{m,\mathrm{restricted}}\ \le_p\ \mathcal C_{m,\mathrm{general}}.$$
--
--   The restricted class (a common $\lambda>0$, every density level in $\{\lambda,2\lambda\}$, at most six genuine breakpoints) is a subclass of the general one, so the identity map on instances and the identity on answers form the reduction. This is the trivial direction used in the proof of Theorem 1 to transfer hardness from restricted to general instances and membership from general to restricted instances.
--
--   **Formalization Note** Search reductions are `CardinalMatching.SearchReduces`; correctness must hold for every answer of the target instance, which requires that the input code determines the instance.
-- source:
--   Kawase, Roy, Sanpui, PPAD-Completeness of Contiguous Envy-Free Cake Cutting with Additive Valuations, STOC 2027 submission #597 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/597.pdf, Theorem 1, printed p.1 and its proof on printed p.11 (restricted instances form a subclass)

import Definitions.hex_5d.hex_35.Def_ContiguousCake597_Approximate_Search

namespace ContiguousCake597.Approximate

theorem restricted_reduces_general (mode : Precision) :
    CardinalMatching.SearchReduces (CakeProblem mode true) (CakeProblem mode false) := by sorry

end ContiguousCake597.Approximate
