-- Prove2me | Theorems.hex_db.hex_a7.Thm_Sublemma_MO_mo_426188
-- name    : Sublemma.MO.mo_426188
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-17T03:00:56.890064+00:00
-- url     : https://prove2.me/theorems/dba7c10e-3cac-5cb2-93cb-3aed5c0c064d
-- title:
--   Quadratic patterns in summands of Goldbach's conjecture
-- statement:
--   # Quadratic patterns in summands of Goldbach's conjecture
--
--   Source: https://mathoverflow.net/questions/426188
--   Credit: @SwetoFill
-- source:
--   https://mathoverflow.net/questions/426188

import Mathlib
import Definitions.hex_22.hex_55.Def_Sublemma_Rem_mo_426188

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_426188 :
    Filter.Tendsto (fun n : ℕ => (quadraticSum n : ℝ) / ((goldbachPrimes n).card : ℝ))
      (Filter.atTop ⊓ Filter.principal {n | Even n ∧ (goldbachPrimes n).Nonempty})
      (nhds 0) := by sorry
end Sublemma.MO
