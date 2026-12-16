-- Prove2me | Theorems.hex_e3.hex_8f.Thm_Sublemma_MO_mo_160530
-- name    : Sublemma.MO.mo_160530
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:28.938923+00:00
-- url     : https://prove2.me/theorems/e38faed8-36bd-54f7-97d9-1a4cc2a05c43
-- title:
--   Nonextendable partial Hadamard matrices with four columns
-- statement:
--   Show that four is the minimum number of pairwise orthogonal sign rows of length four for which no further sign row is orthogonal to every existing row.
-- source:
--   https://mathoverflow.net/questions/160530

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9c.hex_29.Def_Sublemma_Defs_mo_160530

set_option autoImplicit false

open Sublemma.Defs.mo_160530
open Problem

namespace Sublemma.MO
theorem mo_160530 : IsLeast {m : ℕ | ∃ M : Fin m → Fin 4 → Bool, Ortho M ∧
    ¬ ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0} 4 := by sorry
end Sublemma.MO
