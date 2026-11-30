-- Prove2me | Theorems.hex_dc.hex_cd.Thm_Formalism_MainNotions_TestSideCounting_Nv_eq
-- name    : Formalism.MainNotions.TestSideCounting.Nv_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:50:27.64625+00:00
-- url     : https://prove2.me/theorems/dccdf3f4-78e8-55fa-888e-8c7b7a915056
-- title:
--   Test Side Counting: Nv eq
-- statement:
--   The Test Side Counting construction uses the Nv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DgFalseDiag.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DgFalseDiag.lean#L40-L48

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

theorem Formalism.MainNotions.TestSideCounting.Nv_eq (F : Type) [Field F] (m : ℕ) (vec : Bool) (c : Fin (m + 1)) :
    Nv F m vec c = sg F m vec c • Mv F m vec c := by sorry
