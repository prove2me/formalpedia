-- Prove2me | Theorems.hex_f3.hex_43.Thm_WeakTree3_first_move_four_vertex_reduction
-- name    : WeakTree3.first_move_four_vertex_reduction
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-10T15:15:17.730546+00:00
-- url     : https://prove2.me/theorems/f343c0ea-6bf0-5298-81c4-a415b357f10c
-- title:
--   Milestone 2 - Opening normalization: every first tree embeds into a four-vertex tree
-- statement:
--   Every rooted tree with at most four vertices inf-embeds into some rooted tree with exactly four vertices. This normalizes the first move of a bad sequence to a four-vertex opening, reducing the remaining analysis to finitely many cases (FirstOpening.cover in the source formalization).
-- source:
--   Mark Giroux, arXiv:2601.19658 (2026), Theorem 8 / Conjecture 10 https://arxiv.org/abs/2601.19658 ; Zhiqiu Cao, Zhihu (2026-12-04) https://zhuanlan.zhihu.com/p/2112118673288839466 ; Dstty/weak-tree3 Lean repository https://github.com/Dstty/weak-tree3

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions

namespace WeakTree3

theorem first_move_four_vertex_reduction
    (t : RootedTree) (hle : t.vertices.length ≤ 4) :
    ∃ s : RootedTree, s.vertices.length = 4 ∧ Embeds t s := by
  sorry

end WeakTree3
