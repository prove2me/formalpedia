-- Prove2me | Theorems.hex_e5.hex_f6.Thm_Cycbp_half
-- name    : Cycbp.half
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:05:19.360213+00:00
-- url     : https://prove2.me/theorems/e5f61506-e0ab-57d4-9266-66a18d383cc7
-- title:
--   Residues not congruent to $\pm1$ modulo odd $k$ are even representatives $2m$ with $|2m|\le k-3$
-- statement:
--   Let $k\ge5$ be odd and let $\beta$ be an integer with $-2k\le\beta<2k$ that is not congruent to $\pm1$ modulo $k$; explicitly,
--
--   $$\beta\notin\{\,1-2k,\ 1-k,\ 1,\ 1+k,\ -1-k,\ -1,\ k-1,\ 2k-1\,\}.$$
--
--   Then there is an integer $m$ with $3-k\le 2m\le k-3$ such that
--
--   $$\beta\in\{\,2m,\ 2m+k,\ 2m-k,\ 2m+2k,\ 2m-2k\,\}.$$
--
--   This arithmetic fact is used in the paper's 'two-step walk' lemma: repeating the move $c_j\mapsto c_{j\pm2}$ at most $(k-3)/2$ times reaches every cycle index $j+\beta$ with $\beta\not\equiv\pm1 \pmod k$. That lemma serves the theorem 'a cycle with a vertex attached' in the proof of Theorem 1.2 for odd $k$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

theorem half (hk5 : 5 ≤ k) (hko : k % 2 = 1) {β : ℤ} (h0 : -2 * (k : ℤ) ≤ β) (h1 : β < 2 * k)
    (hn : NotPM1 k β) : ∃ m : ℤ, 3 - (k : ℤ) ≤ 2 * m ∧ 2 * m ≤ k - 3 ∧
      (β = 2 * m ∨ β = 2 * m + k ∨ β = 2 * m - k ∨ β = 2 * m + 2 * k ∨ β = 2 * m - 2 * k) := by sorry

end Cycbp
