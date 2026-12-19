-- Prove2me | Theorems.hex_f4.hex_da.Thm_AutobidInapprox_incumbent_item_robust_approx
-- name    : AutobidInapprox.incumbent_item_robust_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:05:11.747758+00:00
-- url     : https://prove2.me/theorems/f4da567b-29b1-5040-be7b-53d611d3003c
-- title:
--   Lemma 3.13 (first case), robust, under $\beta$-approximate equilibria: $m_{e,\sigma}\ge(1-\beta)M$ gives $(1-\beta-\frac{1+\epsilon}{M})x\le\epsilon+2\beta$
-- statement:
--   This is a **robust** form of the [first case of Lemma 3.13 under approximate equilibria](p2m:theorem/2ca86ff0-4d47-5b46-acc5-534e9a31c804). The hypothesis $m_{e,\sigma}=M$ is weakened to $m_{e,\sigma}\ge(1-\beta)M$, which is what the [robust AND gadget](p2m:theorem/b64fe854-4f0a-52b4-91d5-056d331f30eb) delivers for a satisfied edge constraint under Definition 2.5 (Remark 2.7).
--
--   In the edge gadget of Tables 4 and 5:
--
--   1. the **edge autobidder** values the edge item at $1+\varepsilon$ and the **incumbent edge item** at $(1+\varepsilon)/M$;
--   2. the **incumbent edge autobidder** values the incumbent edge item at $1$;
--   3. the autobidders $c_\sigma$, with multipliers $m_{e,\sigma}$, value the edge item at $1/M$.
--
--   Let $(\boldsymbol m,\boldsymbol x)$ be a $\beta$-approximate autobidding equilibrium of an instance containing the edge gadget, with $\beta(1+\varepsilon)<\varepsilon$. Suppose $m_{e,\sigma}\ge(1-\beta)M$ for some label $\sigma$. Then the fraction $x$ of the incumbent edge item obtained by the edge autobidder satisfies
--
--   $$
--   \Big(1-\beta-\frac{1+\varepsilon}{M}\Big)\,x\le\varepsilon+2\beta .
--   $$
--
--   So for small $\beta$ and large $M$ the edge autobidder obtains only an $O(\varepsilon+\beta)$ fraction, and the incumbent edge autobidder keeps almost all of the incumbent item. This is the "satisfied edge" half of the welfare accounting (9) behind Theorem 3.14.
--
--   **Formalization Note** The gadget is the structure `EdgeGadget`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.13 (p. 16, proof p. 29), Tables 4-5 (pp. 14-16), Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Lemma 3.13, first case, robust form, under approximate equilibria** (arXiv:2602.09110v1,
Lemma 3.13, p. 16 and proof p. 29, and Remark 2.7). In an instance containing the edge gadget of
Tables 4 and 5, let `(m, x)` be a `β`-approximate autobidding equilibrium (Definition 2.5) with
`β(1 + ε) < ε`. If `m_{e,σ} ≥ (1 − β) M` for some label `σ` (an approximately "True" edge
constraint, as produced by approximate AND gadgets), then the fraction `x` of the incumbent edge item
obtained by the edge autobidder satisfies `(1 − β − (1+ε)/M) · x ≤ ε + 2β`. -/
theorem incumbent_item_robust_approx {N S L : Type} [Fintype N] [Fintype S] (I : Instance N S) (ε β : ℝ)
    (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem) (hε : 0 < ε)
    (hβ : β * (1 + ε) < ε) (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (σ : L) (hσ : (1 - β) * I.M ≤ m (c σ)) :
    (1 - β - (1 + ε) / I.M) * x edgeB incItem ≤ ε + 2 * β := by
  sorry

end AutobidInapprox
