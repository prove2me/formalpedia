-- Prove2me | Theorems.hex_fe.hex_0c.Thm_RazborovPerm_corollary_lemma_2
-- name    : RazborovPerm.corollary_lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:49.258015+00:00
-- url     : https://prove2.me/theorems/fe0cb771-86c9-556a-a03b-ebfb7589ace8
-- title:
--   Corollary of Lemma 2 — a closed $\mathfrak U_1$ has at most $s!\,r^s$ minimal members
-- statement:
--   For every $m\ge1$, with $s,r$ given by (20)–(21): if $\mathfrak U_1\subseteq\mathfrak U$ is closed, then $|\mathfrak U_1^b|\le s!\,r^s$.
--
--   Differences from the source:
--   - encoding: m the size of an m × m matrix → m ≥ 1; reason: log₂ m in (20)–(21) is defined for m ≥ 1
--   - encoding: card 𝔘1^b → Set.ncard of the set of minimal members; reason: 𝔘1 is a set of graphs on a finite vertex set, hence finite, so ncard is its cardinality
-- source:
--   Razborov, Math. Notes 37 (1985), Corollary (unnumbered, Sec. 3, PDF 6), p. 490

import Mathlib
import Definitions.hex_41.hex_94.Def_RazborovPerm_Permanent
import Definitions.hex_7e.hex_9c.Def_RazborovPerm_Random

set_option autoImplicit false

namespace RazborovPerm

/-- Corollary of Lemma 2 (Razborov, Math. Notes 37 (1985), p. 490): if `𝔘₁ ⊆ 𝔘` is closed, then
`card 𝔘₁ᵇ ≤ s! · r^s` (`s`, `r` given by (20)–(21)). -/
theorem corollary_lemma_2 (m : ℕ) (hm : 1 ≤ m) (U₁ : Set (Finset (Fin m × Fin m)))
    (hU₁ : IsClosedFamily m U₁) :
    (minimalMembers U₁).ncard ≤ (sParam m).factorial * rParam m ^ sParam m := by sorry

end RazborovPerm
