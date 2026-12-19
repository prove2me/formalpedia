-- Prove2me | Theorems.hex_f7.hex_09.Thm_UpperTheory_V_Af_Tw_splitIso
-- name    : UpperTheory.V.Af.Tw.splitIso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T13:53:27.41175+00:00
-- url     : https://prove2.me/theorems/f70919cb-72d1-5db6-a6b4-9b4642abe51b
-- title:
--   Tw: split Iso
-- statement:
--   The Tw construction uses the split Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TwistedAutomorphicForms/SplitIso.lean#L7-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TwistedAutomorphicForms/SplitIso.lean#L7-L50

import Definitions.hex_f5.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TwistedAutomorphicForms_EqOneOfMemLev
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_ba.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallLeExp
import Definitions.hex_a4.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TwistedAutomorphicForms_SplitIso
import Theorems.hex_00.hex_df.Thm_Formalism_UG_Final_SplitIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global.SemiLocal

theorem UpperTheory.V.Af.Tw.splitIso :
    UpperTheory.V.Af.Tw.SplitIso := by sorry
