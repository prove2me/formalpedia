-- Prove2me | Theorems.hex_f0.hex_b5.Thm_Cycbp_card_minus_two
-- name    : Cycbp.card_minus_two
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:47:43.99698+00:00
-- url     : https://prove2.me/theorems/f0b57ead-1023-5e27-9a95-a109858a6e5f
-- title:
--   Removing two vertices shrinks a colour class by at most two
-- statement:
--   Let $V$ be a finite set, let $s:V\to\{\text{true},\text{false}\}$ be any map, let $b$ be one of the two values, and let $u,w\in V$. Then
--
--   $$
--   \bigl|\{v\in V:\ s(v)=b\}\bigr|\ \le\ \bigl|\{v\in V:\ s(v)=b,\ v\ne u,\ v\ne w\}\bigr|+2 .
--   $$
--
--   This counting lemma is used in the clique lemma for stable graphs, where after setting aside two prescribed vertices one still needs enough vertices on a side of size at least $k/2$ to build a path on $k$ vertices. That lemma is part of the structure analysis of stable graphs for the even-$k$ upper bound of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Mathlib.Data.List.GetD

namespace Cycbp

universe u

theorem card_minus_two {V : Type u} [Fintype V] [DecidableEq V] (s : V → Bool) (b : Bool) (u w : V) :
    (Finset.univ.filter (fun v => s v = b)).card ≤
      (Finset.univ.filter (fun v => s v = b ∧ v ≠ u ∧ v ≠ w)).card + 2 := by sorry

end Cycbp
