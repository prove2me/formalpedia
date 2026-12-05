-- Prove2me | Theorems.hex_fa.hex_f0.Thm_TrulySubcubicAPSP_Corollary_aligned_cache_minPlus
-- name    : TrulySubcubicAPSP.Corollary_aligned_cache_minPlus
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T08:21:30.527726+00:00
-- url     : https://prove2.me/theorems/faf024c4-166a-50e8-8ab1-fb5aace6e8c2
-- title:
--   Corollary cor:aligned-cache-apsp — (min,+)-product in O(n^{2.99294792})
-- statement:
--   Under the same Walsh-reindexed five-term embedding and shared-factor polynomial cache at the certified constants $c=10.66550171$, $\theta=0.06529782140$, $b=0.04604634600$, $(R,S)=(10^9,768979045)$, the exact $(\min,+)$-product of two $n\times n$ integer matrices with polynomially bounded entries is computed deterministically in $O(n^{2.99294792})$. This is the same exponent obtained for all-edges Exact Triangle and APSP by Corollary cor:aligned-cache-apsp.
-- source:
--   https://github.com/shreshth-s/thin-matrix-results/blob/8a21eaae81599913dba562727e03a9b48c36a5b9/outputs/exponent-improvement.tex, Corollary cor:aligned-cache-apsp

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.Corollary_aligned_cache_minPlus :
    TrulySubcubicAPSP.MinPlusProduct.SolvedInTime 2.99294792 := by
  sorry
