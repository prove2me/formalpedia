-- Prove2me | Theorems.hex_e3.hex_57.Thm_Formalism_RepresentationBoundsCohomology_SplitClassesAll_tbWIn
-- name    : Formalism.RepresentationBoundsCohomology.SplitClassesAll.tbWIn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:08:22.884017+00:00
-- url     : https://prove2.me/theorems/e357c85c-ff41-58da-bca8-c6f1faaf98e2
-- title:
--   Split Classes All: tb WIn
-- statement:
--   The Split Classes All construction uses the tb WIn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitClassesAll/SplitClassesProofs/WFromFirstPredicates.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitClassesAll/SplitClassesProofs/WFromFirstPredicates.lean#L17-L28

import Definitions.hex_a0.hex_e4.Def_Formalism_WachLatticeTwists_SplitClassesAll_HZeroFromWInputsStatement
import Definitions.hex_62.hex_08.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_HZeroFromWFull
import Definitions.hex_c9.hex_2a.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_TheoremNFiveTopSplitTb
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
import Definitions.hex_ff.hex_0b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_FreeMembershipHeightOne
import Definitions.hex_0d.hex_c9.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_Imports
import Definitions.hex_de.hex_9b.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_WFromFirstPredicates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Matrix Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JW Polynomial
open scoped TensorProduct

theorem Formalism.RepresentationBoundsCohomology.SplitClassesAll.tbWIn : StatTBWIn := by sorry
