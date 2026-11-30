-- Prove2me | Theorems.hex_db.hex_be.Thm_Formalism_MainNotions_CrystallineLiftingInputs_OL_OL_dvr
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.OL.OL_dvr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:22:17.682152+00:00
-- url     : https://prove2.me/theorems/dbbebeed-1b5f-5187-8381-01887cfce882
-- title:
--   OL: OL dvr
-- statement:
--   The OL construction uses the OL dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CompleteOfPow.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CompleteOfPow.lean#L40-L49

import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.OL
open Formalism.BasicNotions Formalism.BasicNotions.Loc IsLocalRing
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.CrystallineLiftingInputs.OL.OL_dvr (P : LocPrime l) (LL : FinExt l) : IsDiscreteValuationRing ↥(OL LL) := by sorry
