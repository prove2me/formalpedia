-- Prove2me | Theorems.hex_f7.hex_00.Thm_CatalyticSorting494_Sorting_cook_symmetric_gate_step
-- name    : CatalyticSorting494.Sorting.cook_symmetric_gate_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:36:59.591374+00:00
-- url     : https://prove2.me/theorems/f7005c03-b322-544d-a46c-ead289aa8e36
-- title:
--   Cook trick: one symmetric gate is computed by steps i)–v)
-- statement:
--   This is the single-gate identity behind the recursive evaluation of symmetric circuits (the Cook trick) in the proof of Theorem 1.1.
--
--   Let $N\ge 1$ and $m > f$, and let $g$ be a symmetric gate of fan-in $f$ with truth table $\mathrm{table}:\{0,\dots,f\}\to\{0,1\}$ (its output when exactly $t$ of its inputs are $1$). Its output register holds $R\in\mathbb Z/N$, and its helper registers are $H:\mathbb Z/m\to\mathbb Z/N$. Let $i\in\mathbb Z/m$ be the index computed in step i), and let $s\le f$ be the number of ones among the gate's inputs, so the index computed in step iii) is $j=i+s$.
--
--   Step iii) adds $1$ to $H(j-t)$ for every $t\in\{0,\dots,f\}$ with $\mathrm{table}(t)=1$. Write $H'$ for the result. Steps i) and v) subtract $H(i)$ from $R$ and then add back $H'(i)$. The claim is that this computes the gate:
--   $$
--   R - H(i) + H'(i) \;=\; R + [\mathrm{table}(s)=1] \pmod N,
--   \qquad H'(i) = H(i) + \#\{\,t\le f : \mathrm{table}(t)=1,\ i = (i+s)-t \text{ in } \mathbb Z/m\,\}.
--   $$
--
--   The identity holds because $t\mapsto t \bmod m$ is injective on $\{0,\dots,f\}$ when $m>f$, so exactly one $t$ (namely $t=s$) can hit the index $i$.
--
--   **Formalization Note** The source takes the helper index modulo the fan-in $f_g$. Then the counts $t=0$ and $t=f_g$ collide, and the step is wrong when the table outputs $1$ at both. This statement uses any modulus $m>f$, for example a power of two at least $f+1$.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory: Catalytic algorithms break time-space lower bounds, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, pp. 11-12, proof of Theorem 1.1, steps i)-v) and the paragraph after them

import Mathlib

namespace CatalyticSorting494.Sorting

theorem cook_symmetric_gate_step {N m : ℕ} (f s : ℕ) (hfm : f < m) (hs : s ≤ f)
    (table : ℕ → Bool) (H : ZMod m → ZMod N) (R : ZMod N) (i : ZMod m) :
    R - H i + (H i + (((Finset.range (f + 1)).filter
        (fun t => table t = true ∧ i = (i + (s : ZMod m)) - (t : ZMod m))).card : ZMod N)) =
      R + (if table s then 1 else 0) := by sorry

end CatalyticSorting494.Sorting
