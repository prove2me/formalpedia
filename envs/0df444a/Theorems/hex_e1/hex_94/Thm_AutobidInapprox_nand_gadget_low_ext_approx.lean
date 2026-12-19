-- Prove2me | Theorems.hex_e1.hex_94.Thm_AutobidInapprox_nand_gadget_low_ext_approx
-- name    : AutobidInapprox.nand_gadget_low_ext_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:43:23.443279+00:00
-- url     : https://prove2.me/theorems/e19447d0-7c47-5a6d-b334-649975f400f6
-- title:
--   NAND gadget (Lemma 3.8), a low input, extended form, under $\beta$-approximate equilibria: $m_o\ge(1-\beta)M$
-- statement:
--   This is an **extended form** of [the NAND lemma](p2m:theorem/9cf107bb-9ae2-5ecd-a1b3-36ff36895c15): the output $o$ is allowed to value items outside the gadget, provided it wins no part of them. This is exactly the situation when $o$ is in turn the input of another gadget (e.g. of a NOT gadget, to build an AND gadget), where $o$ values the downstream gadget's input item but never wins it (cf. Lemma 3.7, conservative extensions).
--
--   This is the second case of the NAND gadget (Lemma 3.8: if $m\in[1,1+\epsilon]$ or $m'\in[1,1+\epsilon]$, then the output is $M$) for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). The reserve prices of Table 2 are simulated (Appendix B), and the resulting price ranges are hypotheses.
--
--   Let $I$ be an instance with multiplier cap $M$, let $\epsilon>0$ and $\beta\ge0$, and let $o$ be the output autobidder of a NAND gadget (Table 2, $\eta=1$). That is, $o$ values four distinct items $i_1,i_2,i_3,i_4$ at
--
--   $$
--   v_{o,i_1}=v_{o,i_2}=\tfrac12+\epsilon,\qquad v_{o,i_3}=1,\qquad v_{o,i_4}=\frac1{2M},
--   $$
--
--   and, on every other item $j$, either $x_{o,j}=0$ or $v_{o,j}=0$: the output may value further items as long as it wins no part of them. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium, and write $p_j$ for the highest bid of the autobidders other than $o$ on item $j$. Assume:
--
--   1. the first input is low ($m\le1+\epsilon$), so $p_{i_1}\le\frac{1+\epsilon}{2M}$;
--   2. the second input is at most $M$, so $p_{i_2}\le\frac12$;
--   3. the simulated reserve on $i_3$ is at most $\frac{1+3\epsilon}{(1-\beta)^2}$, and the one on $i_4$ is at least $\frac12$.
--
--   Assume also $\beta(1+2\epsilon)<2\epsilon$, $1+\epsilon\le M$, $1<(1-\beta)M$, and
--
--   $$
--   (1+\beta)\Big(\frac{1+\epsilon}{2M}+\frac12\Big)<1+2\epsilon,\qquad (1+\beta)\Big(\frac{1+\epsilon}{2M}+\frac12+\frac{1+3\epsilon}{(1-\beta)^2}\Big)<2+2\epsilon .
--   $$
--
--   Then
--
--   $$
--   m_o\ge(1-\beta)M .
--   $$
--
--   For $\beta=0$ this is the paper's conclusion $m_o=M$ when some input is low: NAND(False, ·) = True. The roles of the two inputs are symmetric, so the same holds when the second input is the low one. The companion case is [both inputs $M$](p2m:theorem/daeb3fda-f015-5a36-964d-d1aa3507796d).
--
--   **Formalization Note** The price $p_j$ is `I.highestOther m o j`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.8 (p. 13) and its proof in Section A.2 (pp. 27-28, case m or m' in [1, 1+eps]), Table 2; reserve prices simulated per Appendix B (Lemma B.1, footnote 13); Definition 2.5 and Remark 2.7; Lemma 3.7 (conservative extension)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **NAND gadget, second case, for approximate equilibria, extended form** (arXiv:2602.09110v1, Lemma 3.8 and its
proof, pp. 27-28, case `m ∈ [1, 1 + ε]` or `m' ∈ [1, 1 + ε]`; Table 2; Definition 2.5 and
Remark 2.7). Let `o` be the output autobidder of a NAND gadget inside an instance `I` (`η = 1`):
`o` values items `i₁, i₂, i₃, i₄` at `1/2 + ε`, `1/2 + ε`, `1`, `1/(2M)`; on every other item `o`
wins nothing or has value `0` (so `o` may also be the input of another gadget, cf. Lemma 3.7). Suppose that in a `β`-approximate autobidding equilibrium the first input autobidder has a low
multiplier, so that the highest competing bid faced by `o` on `i₁` is at most `(1 + ε)/(2M)`, the
highest competing bid on `i₂` is at most `1/2` (second input at most `M`), and the reserve prices of
Table 2 are simulated approximately: the highest competing bid on `i₃` is at most
`(1 + 3ε)/(1 − β)²` and on `i₄` at least `1/2`. If `β(1 + 2ε) < 2ε`, `1 + ε ≤ M`,
`1 < (1 − β) M`, `(1 + β)((1 + ε)/(2M) + 1/2) < 1 + 2ε` and
`(1 + β)((1 + ε)/(2M) + 1/2 + (1 + 3ε)/(1 − β)²) < 2 + 2ε`, then `m_o ≥ (1 − β) M`. -/
theorem nand_gadget_low_ext_approx {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (ε β : ℝ) (o : N) (i₁ i₂ i₃ i₄ : S) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (v1 : I.val o i₁ = 1 / 2 + ε) (v2 : I.val o i₂ = 1 / 2 + ε) (v3 : I.val o i₃ = 1)
    (v4 : I.val o i₄ = 1 / (2 * I.M))
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβε : β * (1 + 2 * ε) < 2 * ε) (hM1 : 1 + ε ≤ I.M)
    (hMβ : 1 < (1 - β) * I.M)
    (hA : (1 + β) * ((1 + ε) / (2 * I.M) + 1 / 2) < 1 + 2 * ε)
    (hB : (1 + β) * ((1 + ε) / (2 * I.M) + 1 / 2 + (1 + 3 * ε) / (1 - β) ^ 2) < 2 + 2 * ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (v0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → j ≠ i₄ → x o j = 0 ∨ I.val o j = 0)
    (hP1 : I.highestOther m o i₁ ≤ (1 + ε) / (2 * I.M)) (hP2 : I.highestOther m o i₂ ≤ 1 / 2)
    (hP3u : (1 - β) ^ 2 * I.highestOther m o i₃ ≤ 1 + 3 * ε)
    (hP4 : 1 / 2 ≤ I.highestOther m o i₄) :
    (1 - β) * I.M ≤ m o := by
  sorry

end AutobidInapprox
