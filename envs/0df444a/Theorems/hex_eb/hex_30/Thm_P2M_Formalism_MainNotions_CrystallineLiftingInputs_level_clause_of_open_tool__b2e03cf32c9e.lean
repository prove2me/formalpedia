-- Prove2me | Theorems.hex_eb.hex_30.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_level_clause_of_open_tool__b2e03cf32c9e
-- name    : P2M_Formalism_MainNotions_CrystallineLiftingInputs_level_clause_of_open_tool__b2e03cf32c9e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:11.502131+00:00
-- url     : https://prove2.me/theorems/eb30a3fd-f337-5562-bf60-138b2c579f8d
-- title:
--   P2 M Formalism Main Notions Crystalline Lifting Inputs level clause of open tool  b2e03cf32c9e: P2 M Formalism Main Notions Crystalline Lifting Inputs level clause of open tool  b2e03cf32c9e
-- statement:
--   The P2 M Formalism Main Notions Crystalline Lifting Inputs level clause of open tool  b2e03cf32c9e construction uses the P2 M Formalism Main Notions Crystalline Lifting Inputs level clause of open tool  b2e03cf32c9e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L314-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L314-L319

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions

theorem P2M_Formalism_MainNotions_CrystallineLiftingInputs_level_clause_of_open_tool__b2e03cf32c9e (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (h6 : adm6 D HW F)
    (h : ∀ (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (hg : Loc.Good K 1 LL)
      [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))], QToolOpen ((HW l).W K 1 LL hg)) :
    adm13 D HW F Cm := by sorry

alias «Formalism».«MainNotions».«CrystallineLiftingInputs».«level_clause_of_open_tool'» := P2M_Formalism_MainNotions_CrystallineLiftingInputs_level_clause_of_open_tool__b2e03cf32c9e
