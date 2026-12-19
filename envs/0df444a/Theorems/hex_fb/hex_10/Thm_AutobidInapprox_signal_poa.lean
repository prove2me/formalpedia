-- Prove2me | Theorems.hex_fb.hex_10.Thm_AutobidInapprox_signal_poa
-- name    : AutobidInapprox.signal_poa
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:49:09.133325+00:00
-- url     : https://prove2.me/theorems/fb109bc1-f49a-579c-85b8-a89149f69eaa
-- title:
--   Price of anarchy $2-\gamma$ under reserve prices set to $\gamma$-approximate signals
-- statement:
--   Section 3.4 of the paper (p. 18) compares Theorem 3.19 with known price-of-anarchy bounds under machine-learned advice: "With only reserve prices set to approximate signals per Definition 3.16, Balseiro et al. [2021] established a weaker $2-\gamma$ PoA bound." This lemma proves that bound in the paper's model.
--
--   Let $I$ be an autobidding instance with a nonempty finite set of autobidders and nonnegative values $v_{ij}\ge0$. Each autobidder $i$ faces its signal $\mathrm{sig}_{ij}\in[\gamma v_{ij},v_{ij}]$ as a reserve price on item $j$ (Definition 3.16), with $\gamma\le1$; item reserve prices may also be present. Let $(\boldsymbol m,\boldsymbol x)$ be an autobidding equilibrium in which every item is fully allocated, $\sum_ix_{ij}=1$. Then
--
--   $$\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)\ \le\ (2-\gamma)\cdot\mathrm{LWel}(\boldsymbol x).$$
--
--   For $\gamma=0$ this recovers [Proposition 2.6](p2m:theorem/a86e6a68-4e43-5a88-9d7a-4f9b092951fd). As $\gamma\to1$ the bound tends to $1$: accurate signals make every equilibrium nearly efficient. Theorem 3.19's hardness threshold $2/(1+\gamma+\epsilon)$ lies below $2-\gamma$, consistent with the "interesting gap for future research" the paper points out.
--
--   **Formalization Note** The hypothesis that every item is fully allocated cannot be dropped. With a signal equal to the value, $\mathrm{sig}_{ij}=v_{ij}$, the equilibrium notion (the reserve as a fictitious bidder, Remark 2.2) allows a tie at the reserve in which the item stays unsold.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 3.4, p. 18 (after Theorem 3.19): 'With only reserve prices set to approximate signals per Definition 3.16, Balseiro et al. [2021] established a weaker 2 - gamma PoA bound'; Balseiro, Deng, Mao, Mirrokni, Zuo, Robust auction design in the auto-bidding world, NeurIPS 2021

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Price of anarchy `2 − γ` under reserve prices set to γ-approximate signals** (Balseiro et al.
2021, as recalled in arXiv:2602.09110v1, Section 3.4, p. 18: "With only reserve prices set to
approximate signals per Definition 3.16, Balseiro et al. [2021] established a weaker `2 − γ` PoA
bound"). At an autobidding equilibrium with γ-approximate signals (`0 ≤ γ ≤ 1`), nonnegative values,
and every item fully allocated, `sup LWel(x*) ≤ (2 − γ) · LWel(x)`. -/
theorem signal_poa {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) :
    I.optAllocWelfare ≤ (2 - γ) * I.welfare x := by
  sorry
end AutobidInapprox
