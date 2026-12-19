-- Prove2me | Theorems.hex_ee.hex_bc.Thm_AutobidInapprox_msafe_two_bidders
-- name    : AutobidInapprox.msafe_two_bidders
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:13:59.933704+00:00
-- url     : https://prove2.me/theorems/eebcd1c3-5475-5c71-ad9a-d0d8665c1f41
-- title:
--   Safe multipliers for two autobidders competing for one item
-- statement:
--   This theorem computes the safe multiplier of Definition 4.7 (Item 2) in the simplest competitive situation: two autobidders and one item.
--
--   Autobidder $0$ values the item at $a>0$ and autobidder $1$ at $b>0$; the multiplier cap is $M>1$ and there is no reserve price. Recall (Definition 4.6) that $[1,m]$ is *pacing dominated* for autobidder $0$ if some $m'\in(m,M]$ has the following property: for every multiplier $m_1\in[1,M]$ of the competitor, if autobidder $0$ holds a highest bid with $m'$, then it strictly outbids the competitor with multiplier $1$. The safe multiplier is
--   $$
--   m_{\mathrm{safe},0} = (1-\mu)\sup\{m\ge 1 : [1,m]\ \text{is pacing dominated}\},
--   $$
--   with $\sup\emptyset = 0$. Then:
--
--   1. if $M b < a$ (autobidder $0$ outbids the competitor even at multiplier $1$ against $M$), then $m_{\mathrm{safe},0} = (1-\mu)M$;
--   2. if $a < b$ (low multipliers never win the item), then $m_{\mathrm{safe},0} = (1-\mu)\min\{M,\ b/a\}$;
--   3. if $b \le a \le M b$ (the item is genuinely contested), then no interval $[1,m]$ is pacing dominated and $m_{\mathrm{safe},0} = 0$.
--
--   The theorem identifies when the safe multiplier is informative. It is positive exactly when autobidder $0$ either always wins the item outright or cannot win it at small multipliers. In the contested regime the definition yields $m_{\mathrm{safe},0}=0$, so the preconditions of Lemma 4.8, which require values of the update rule in $[1,M]$ equal to $m_{\mathrm{safe},0}$ below ratio $1$, cannot be met for that autobidder.
--
--   **Formalization Note** The instance is `Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) : Instance (Fin 2) (Fin 1)`, and the safe multiplier is the platform definition `msafe μ 0`, which takes $\sup\emptyset=0$ (`Real.sSup_empty`).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.6, Definition 4.7 Item 2 and the remark after Definition 4.6 (pp. 20-21)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Safe multipliers for one contested item** (arXiv:2602.09110v1, Definitions 4.6 and 4.7,
Item 2, p. 21). Two autobidders compete for a single item, autobidder `0` valuing it at `a > 0`
and autobidder `1` at `b > 0`, with multiplier cap `M > 1` and no reserve price. The safe multiplier
`m_{safe,0} = (1 − μ) sup{m ≥ 1 : [1, m] pacing dominated}` of autobidder `0` is:
1. `(1 − μ) M` if `M b < a` (autobidder `0` wins at every multiplier);
2. `(1 − μ) min{M, b/a}` if `a < b` (multipliers below `b/a` never win);
3. `0` if `b ≤ a ≤ M b`: then no interval `[1, m]` is pacing dominated. -/
theorem msafe_two_bidders (a b M μ : ℝ) (ha : 0 < a) (hb : 0 < b) (hM : 1 < M) :
    (M * b < a → (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 2) (Fin 1)).msafe μ 0 = (1 - μ) * M) ∧
    (a < b → (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 2) (Fin 1)).msafe μ 0 = (1 - μ) * min M (b / a)) ∧
    (b ≤ a → a ≤ M * b → (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 2) (Fin 1)).msafe μ 0 = 0) := by
  sorry

end AutobidInapprox
