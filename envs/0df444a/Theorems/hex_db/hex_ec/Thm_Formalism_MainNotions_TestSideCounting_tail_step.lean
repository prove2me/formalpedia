-- Prove2me | Theorems.hex_db.hex_ec.Thm_Formalism_MainNotions_TestSideCounting_tail_step
-- name    : Formalism.MainNotions.TestSideCounting.tail_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:05:43.919898+00:00
-- url     : https://prove2.me/theorems/dbec4be3-2569-5821-82bd-24132021ef56
-- title:
--   Test Side Counting: tail step
-- statement:
--   The Test Side Counting construction uses the tail step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DgFalseDiag.lean#L113-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DgFalseDiag.lean#L113-L121

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Definitions.hex_42.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DgFalseDiag
import Theorems.hex_c0.hex_df.Thm_Formalism_L2_G_Model_Nv_false_eq
import Theorems.hex_ed.hex_e4.Thm_Formalism_L2_G_Model_Nv_true_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model (Nv Nv_true_eq Nv_false_eq)
open scoped MonomialOrder

theorem Formalism.MainNotions.TestSideCounting.tail_step {k : ℕ} (f : Fin k → ℕ) (n : ℕ) (hn : n < k) :
    (∑ c : Fin k with n ≤ c.val, f c) = f ⟨n, hn⟩ + ∑ c : Fin k with n + 1 ≤ c.val, f c := by sorry
