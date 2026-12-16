-- Prove2me | Theorems.hex_f7.hex_27.Thm_Sublemma_OEIS_oeis_a261491
-- name    : Sublemma.OEIS.oeis_a261491
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:22.093375+00:00
-- url     : https://prove2.me/theorems/f727289a-b767-517d-8250-22de30aabde4
-- title:
--   A261491 and the parity of polyomino perimeters
-- statement:
--   Is the minimum perimeter of an edge-connected polyomino of $n\ge1$ unit squares always $\lceil 2+\sqrt{8n-4}\rceil$?
-- source:
--   https://oeis.org/A261491

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_b4.hex_11.Def_Sublemma_Defs_oeis_a261491

set_option autoImplicit false

open Sublemma.Defs.oeis_a261491
open Problem

namespace Sublemma.OEIS
theorem oeis_a261491 : ∀ n : Nat, 1 ≤ n →
      IsMinimumPerimeter n (Nat.ceil (2 + Real.sqrt (8 * (n : Real) - 4))) := by sorry
end Sublemma.OEIS
