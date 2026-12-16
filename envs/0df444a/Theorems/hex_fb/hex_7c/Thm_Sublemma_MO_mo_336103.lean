-- Prove2me | Theorems.hex_fb.hex_7c.Thm_Sublemma_MO_mo_336103
-- name    : Sublemma.MO.mo_336103
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:14.173477+00:00
-- url     : https://prove2.me/theorems/fb7c7506-aafa-50a5-949c-d9ccb06406f0
-- title:
--   A sharp threshold for triple products in S₃
-- statement:
--   Find the least natural number $t$ such that every generating subset $X$ of $S_3$ with $|X|>t$ satisfies $X^3=S_3$. The answer is $3$.
-- source:
--   https://mathoverflow.net/questions/336103

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open Pointwise

namespace Sublemma.MO
theorem mo_336103 :
    IsLeast {t : ℕ | ∀ X : Finset (Equiv.Perm (Fin 3)), t < X.card →
        Subgroup.closure (X : Set (Equiv.Perm (Fin 3))) = ⊤ → X * X * X = Finset.univ} 3 := by sorry
end Sublemma.MO
