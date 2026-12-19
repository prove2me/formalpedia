-- Prove2me | Theorems.hex_e5.hex_16.Thm_AutobidInapprox_signal_revenue_poa_tight
-- name    : AutobidInapprox.signal_revenue_poa_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:00:21.990903+00:00
-- url     : https://prove2.me/theorems/e516e80b-21e0-539a-857e-f4e8ad5fd759
-- title:
--   The revenue price of anarchy $1/\gamma$ under signal reserves is tight
-- statement:
--   [signal_revenue_poa](p2m:theorem/9cf324d7-c35a-5dce-941d-ec7923101bbf) proves the revenue price-of-anarchy bound $1/\gamma$ under reserve prices set to $\gamma$-approximate signals, which the paper attributes to Balseiro et al. (2021) (p. 17). This lemma shows the bound is attained.
--
--   For every $\gamma\in(0,1)$ there is an autobidding instance with the following properties:
--
--   1. two autobidders $A,B$ and one item, with values $v_A=1$ and $v_B=\delta:=\gamma/2$;
--   2. no item reserve price, and signals $\mathrm{sig}_A=\gamma$, $\mathrm{sig}_B=\gamma\delta$, used as reserve prices; these are $\gamma$-approximate;
--   3. multiplier bound $M=2/\gamma$;
--   4. two fully allocated autobidding equilibria, both giving the item to $A$:
--      - $m_A=1$, $m_B=M$: $B$ bids $M\delta=1$, so $A$ pays $1$ and the revenue is $1$;
--      - $m_A=M$, $m_B=1$: $B$ bids only $\delta<\gamma$, so $A$ pays its reserve $\gamma$ and the revenue is $\gamma$;
--   5. optimal welfare $1$.
--
--   So the ratio between the revenues of the best and the worst equilibrium is exactly $1/\gamma$. Theorem 3.17 rules out efficiently approximating the revenue-optimal equilibrium within $1/(\gamma+\epsilon)$ in general.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 3.4, p. 17: Definition 3.16 and the remark after Theorem 3.17 on the revenue PoA bound 1/gamma of Balseiro et al. 2021

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
noncomputable section
open Classical

namespace AutobidInapprox
/-- **The revenue price of anarchy `1/γ` under signal reserves is tight** (arXiv:2602.09110v1,
Section 3.4, p. 17: the "PoA bound (with respect to revenue) of `1/γ` established by Balseiro et
al. [2021]"). For every `γ ∈ (0, 1)` there is an instance with two autobidders, one item, no item
reserve price and γ-approximate signals as reserve prices, with two fully allocated autobidding
equilibria whose revenues are `1` and `γ`, while the optimal welfare is `1`. -/
theorem signal_revenue_poa_tight (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ (I : Instance (Fin 2) (Fin 1)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 1 → ℝ)
      (m' : Fin 2 → ℝ) (x' : Fin 2 → Fin 1 → ℝ),
      I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧
      I.IsEquilibrium m x ∧ (∀ j, ∑ i, x i j = 1) ∧
      I.IsEquilibrium m' x' ∧ (∀ j, ∑ i, x' i j = 1) ∧
      I.revenue m x = 1 ∧ I.revenue m' x' = γ ∧ I.optAllocWelfare = 1 := by
  sorry
end AutobidInapprox
