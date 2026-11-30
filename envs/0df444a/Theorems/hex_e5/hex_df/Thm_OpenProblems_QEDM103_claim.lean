-- Prove2me | Theorems.hex_e5.hex_df.Thm_OpenProblems_QEDM103_claim
-- name    : OpenProblems.QEDM103.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:53:13.720034+00:00
-- url     : https://prove2.me/theorems/e5df4cd7-7180-5c10-9cb4-89f388dc687d
-- title:
--   Order of magnitude of ex(n, C_8)
-- statement:
--   Determine whether $\mathrm{ex}(n,C_8)=\Theta(n^{5/4})$. Known: $\Omega(n^{6/5})\le\mathrm{ex}(n,C_8)\le O(n^{5/4})$. (In general $\mathrm{ex}(n,C_{2k})=O(n^{1+1/k})$ by Bondy-Simonovits, with matching order known only for $k\in\{2,3,5\}$; the lower bound $n^{6/5}$ comes from generalized hexagons and equals the Lazebnik-Ustimenko-Woldar bound $n^{1+2/(3k-3+\epsilon)}$ with $k=4,\epsilon=1$.) Equivalently (given the upper bound): are there $c>0$ and $N$ such that for every $n\ge N$ some $C_8$-free graph on $n$ vertices has $\ge c\,n^{5/4}$ edges? Any exponent above $6/5$ would also be progress.
-- source:
--   QED open problem QED-M103, https://floration.github.io/QED/#QED-M103

import Mathlib
import Definitions.hex_19.hex_fa.Def_QED_M103

namespace OpenProblems.QEDM103
theorem claim : Claim := by sorry
end OpenProblems.QEDM103
