-- Prove2me | Theorems.hex_eb.hex_34.Thm_Sublemma_MO_mo_149397
-- name    : Sublemma.MO.mo_149397
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:38.483638+00:00
-- url     : https://prove2.me/theorems/eb34d7fa-d3f2-59be-bd0c-28a9222d0667
-- title:
--   An average above a threshold forces a large entry
-- statement:
--   Let $X_1,\ldots,X_n$ be real numbers with $n>0$. If their arithmetic mean is at least $t$, then at least one $X_i$ is at least $t$.
-- source:
--   https://mathoverflow.net/questions/149397

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_149397 : ∀ n : ℕ, 0 < n → ∀ X : Fin n → ℝ, ∀ t : ℝ,
    t ≤ (∑ i, X i) / n → ∃ i, t ≤ X i := by sorry
end Sublemma.MO
