-- Prove2me | Theorems.hex_f5.hex_0c.Thm_MultiAccessLogspace_Halting_lemma_5_3_tape_layout
-- name    : MultiAccessLogspace.Halting.lemma_5_3_tape_layout
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:56:44.948548+00:00
-- url     : https://prove2.me/theorems/f50c7db7-8d77-577c-ab9d-decc2d206fe3
-- title:
--   Lemma 5.3: layout $R=(X_1,Y^{(1)},X_2,Y^{(2)},\dots)$ of the random tape
-- statement:
--   This is the random-tape layout used in the proof of Lemma 5.3.
--
--   The random tape (cells $1,2,3,\dots$) is read as $R=(X_1,Y^{(1)},X_2,Y^{(2)},\dots)$, where each $X_j$ is one bit and each $Y^{(j)}$ is a block of $s$ bits (in the paper $s=n^c+4$). So the $j$-th block $(X_j,Y^{(j)})$ has length $s+1$: the bit $X_j$ sits at cell $(j-1)(s+1)+1$, and the $i$-th bit of $Y^{(j)}$ sits at cell $(j-1)(s+1)+1+i$ for $1\le i\le s$.
--
--   The statement says that this layout is a bijection: every cell $p\ge1$ is
--
--   $$
--   p=(j-1)(s+1)+1+i
--   $$
--
--   for exactly one pair $(j,i)$ with $j\ge1$ and $0\le i\le s$. Here $i=0$ is the simulated random bit $X_j$, and $i\ge1$ is a bit of $Y^{(j)}$. This is why the simulation can keep its own random head at position $(j-1)(s+1)+1$ while $M$'s simulated head is at position $j$, observing exactly $X_j$.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 5.3, proof of Lemma 5.3 (PDF pp. 13-14): "Write R in the form R = (X1, Y(1), X2, Y(2), ...)" and paragraph 'Efficiency': "If M's random tape head is located at position j, then we ensure that our random tape head is located at position (j − 1) · (n^c + 5) + 1, so it is currently observing the symbol X_j."

import Mathlib

namespace MultiAccessLogspace.Halting

theorem lemma_5_3_tape_layout (s : ℕ) (p : ℕ) (hp : 1 ≤ p) :
    ∃! ji : ℕ × ℕ, 1 ≤ ji.1 ∧ ji.2 ≤ s ∧ p = (ji.1 - 1) * (s + 1) + 1 + ji.2 := by sorry

end MultiAccessLogspace.Halting
