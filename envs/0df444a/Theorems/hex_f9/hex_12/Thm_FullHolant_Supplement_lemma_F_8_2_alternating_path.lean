-- Prove2me | Theorems.hex_f9.hex_12.Thm_FullHolant_Supplement_lemma_F_8_2_alternating_path
-- name    : FullHolant.Supplement.lemma_F_8_2_alternating_path
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:33:20.677854+00:00
-- url     : https://prove2.me/theorems/f9124dbb-9284-5e61-90a0-02dfa1adb27e
-- title:
--   Lemma F.8.2 (proof) — a path of anti-diagonal binaries has a unique extension exactly when its length matches the boundary parity
-- statement:
--   Let $L\ge0$ and consider a path with vertices $0,1,\dots,L$ carrying Boolean variables $x_0,\dots,x_L$. Its $i$-th edge $\{i,i+1\}$ ($0\le i<L$) carries an anti-diagonal binary signature $w_i$, that is,
--   $$w_i(\alpha,\alpha)=0\qquad(\alpha\in\{0,1\}).$$
--   Fix boundary values $a,b\in\{0,1\}$. Then the path contracts to a single term:
--   $$\sum_{\substack{x\in\{0,1\}^{L+1}\\ x_0=a,\ x_L=b}}\ \prod_{i=0}^{L-1}w_i(x_i,x_{i+1})=\begin{cases}\displaystyle\prod_{i=0}^{L-1}w_i\bigl(a\oplus[i\text{ odd}],\ \overline{a\oplus[i\text{ odd}]}\bigr), & b=a\oplus[L\text{ odd}],\\[2mm] 0, & \text{otherwise.}\end{cases}$$
--   So the only possible extension is the alternating string $x_j=a\oplus[j\text{ odd}]$, and it exists exactly when the boundary values satisfy $b=a\oplus[L\text{ odd}]$. On a path of odd length this means $b=\bar a$, and the value is the product of the off-diagonal entries met along the alternating string.
--
--   In the proof of Lemma F.8.2, two copies of a height-$d$ mountain with central restriction a matching product are joined by $X$ edges. With both copies central, the matching edges and the connecting $X$ edges are all anti-diagonal. They form two alternating components: a single edge between the first external pair, and a path of length $4d-3$ between the second. Both lengths are odd, so by this lemma every weight-one/weight-one boundary pattern on the two external pairs has exactly one extension. Its coefficient $c_i$ is a product of nonzero entries, hence nonzero.
--
--   **Formalization Note.** The path variables are indexed by `Fin (L+1)` with edges `i.castSucc — i.succ` for `i : Fin L`. The boundary constraints appear as an `if` inside the sum over all strings, and $[i\text{ odd}]$ is `decide (i % 2 = 1)`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.8.2 ('With both copies central, the matching edges and the connecting X-edges form two alternating components: the edge between the first external pair and a path of length 4d−3 between the second. Both lengths are odd, so each weight-one/weight-one boundary pattern has a unique extension and a nonzero coefficient c_i.'), p.F-57 (PDF p.75).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_8_2_alternating_path (L : ℕ) (w : Fin L → Bool → Bool → ℂ) (hw : ∀ i α, w i α α = 0) (a b : Bool) :
    (∑ x : Fin (L + 1) → Bool,
        if x 0 = a ∧ x (Fin.last L) = b then ∏ i : Fin L, w i (x i.castSucc) (x i.succ) else 0) =
      if b = (a ^^ decide (L % 2 = 1)) then
        ∏ i : Fin L, w i (a ^^ decide (i.val % 2 = 1)) (!(a ^^ decide (i.val % 2 = 1)))
      else 0 := by sorry

end FullHolant.Supplement
