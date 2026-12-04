-- Prove2me | Theorems.hex_fa.hex_35.Thm_LL_Decomp588a_rough_below_square_root
-- name    : LL_Decomp588a.rough_below_square_root
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-04T22:33:30.172568+00:00
-- url     : https://prove2.me/theorems/fa3570eb-9af6-5485-a2ea-24939fb175dc
-- title:
--   Buchstab asymptotic for rough numbers in $(t,2t]$, $z\le\sqrt{2t}$
-- statement:
--   Let $w:\mathbb R\to\mathbb R$ be continuous on $[1,\infty)$ with $w(u)=1/u$ for $1\le u\le2$ and $u\,w(u)=1+\int_1^{u-1}w(s)\,ds$ for $u\ge2$. Then for every $\eta>0$ there are reals $T,Z>1$ such that for all reals $t,z$ with $T\le t$, $Z\le z\le t$ and $z^2\le2t$, the number of integers $a$ with $\lfloor t\rfloor<a\le\lfloor2t\rfloor$ having no prime factor $p<z$ differs from $w(\log t/\log z)\,t/\log z$ by at most $\eta\,t/\log z$.
-- source:
--   C. Jia, Acta Arith. 77, 1996, page 262 Lemma 21, with the recurrence of displays 40 and 41 on page 261

import Mathlib
import Definitions.hex_75.hex_e0.Def_LL_Decomp588a_sieved

open Real Finset intervalIntegral

namespace LL_Decomp588a
theorem rough_below_square_root :
    ∀ w : ℝ → ℝ, ContinuousOn w (Set.Ici 1) →
      (∀ u : ℝ, 1 ≤ u → u ≤ 2 → w u = 1 / u) →
      (∀ u : ℝ, 2 ≤ u → u * w u = 1 + ∫ s in (1 : ℝ)..(u - 1), w s) →
    ∀ η : ℝ, 0 < η → ∃ T Z : ℝ, 1 < T ∧ 1 < Z ∧
      ∀ t z : ℝ, T ≤ t → Z ≤ z → z ≤ t → z ^ 2 ≤ 2 * t →
        |((Sieve565.sieved (Ioc ⌊t⌋₊ ⌊2 * t⌋₊) 1 z).card : ℝ) -
            w (log t / log z) * (t / log z)| ≤ η * (t / log z) := by sorry
end LL_Decomp588a
