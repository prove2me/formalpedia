-- Prove2me | Theorems.hex_f6.hex_df.Thm_AgnosticTNS_Aux_LCT_lc_tree_bound
-- name    : AgnosticTNS.Aux.LCT.lc_tree_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:29:04.94905+00:00
-- url     : https://prove2.me/theorems/f6df2680-c867-56ac-ac22-069a2b8783a3
-- title:
--   Learning complexity of trees: $\mathrm{lc}_{d,\chi}(T)\le 3\max\{1,\lceil\log_d\chi^{\Delta-1}\rceil\}$
-- statement:
--   This combines Corollary 5.6 with Corollary 5.15 for trees.
--
--   Let $T$ be a tree on $[n]$ with $n\ge2$ and maximum degree $\Delta$, and let $d\ge2$, $\chi\ge1$. Then the learning complexity of $T$ satisfies
--
--   $$
--   \mathrm{lc}_{d,\chi}(T)\ \le\ \min\Bigl\{\,n,\ 3\max\bigl\{1,\lceil\log_d\chi^{\Delta-1}\rceil\bigr\}\Bigr\}.
--   $$
--
--   By Corollary 5.15, $\mathrm{cc}(T)\le\Delta-1$ (contract leaves one at a time). The bound $\mathrm{lc}_{d,\chi}(G)\le\min\{n,3\max\{1,\lceil\mathrm{cc}(G)\log_d\chi\rceil\}\}$ of Corollary 5.6 is monotone in $\mathrm{cc}(G)$. For fixed $d$ and $\chi$, trees of logarithmic degree therefore have logarithmic learning complexity, and the realisable copy bound (4.74) is polynomial in $n$.
--
--   **Formalization Note** $\lceil\log_d\chi^{c}\rceil$ is `Nat.clog d (χ ^ c)`. The proof imports the platform theorems `AgnosticTNS.Aux.S5.corollary_5_6` and `AgnosticTNS.Aux.C515.tree_contraction_complexity`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Corollary 5.6 (p.41) combined with Corollary 5.15 (p.46)

import Mathlib
import Theorems.hex_20.hex_04.Thm_AgnosticTNS_Aux_S5_corollary_5_6
import Theorems.hex_dc.hex_7e.Thm_AgnosticTNS_Aux_C515_tree_contraction_complexity
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.LCT

theorem lc_tree_bound {n : ℕ} (d χ : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 ≤ n) (hd : 2 ≤ d) (hχ : 1 ≤ χ) :
    lcGraph d T χ ≤ min n (3 * max 1 (Nat.clog d (χ ^ (T.maxDegree - 1)))) := by sorry

end AgnosticTNS.Aux.LCT
