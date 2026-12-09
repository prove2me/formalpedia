-- Prove2me | Theorems.hex_e9.hex_9b.Thm_Casey2026_example1
-- name    : Casey2026.example1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:49:33.312777+00:00
-- url     : https://prove2.me/theorems/e99bc700-20dd-5b11-afbd-d380b98ff54d
-- title:
--   Example 1: a committee satisfying BPI but not Core
-- statement:
--   In the election with voters $\{1,2\}$, candidates $\{a,b,c,d,e\}$, $k=3$, $A_1=\{a,b\}$, $A_2=\{a,c\}$, the committee $W=\{a,d,e\}$ satisfies BPI but not Core.
-- source:
--   M. M. Casey, Two Paths to Core+, arXiv:2612.06283v1 (2026), Example 1

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

namespace Casey2026

theorem example1 :
    BPI (⟨![{0, 1}, {0, 2}], 3⟩ : Election (Fin 2) (Fin 5)) {0, 3, 4} ∧ ¬ Core (⟨![{0, 1}, {0, 2}], 3⟩ : Election (Fin 2) (Fin 5)) {0, 3, 4} := by sorry

end Casey2026
