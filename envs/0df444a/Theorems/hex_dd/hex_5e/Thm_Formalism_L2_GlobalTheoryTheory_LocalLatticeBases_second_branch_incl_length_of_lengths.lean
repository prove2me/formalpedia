-- Prove2me | Theorems.hex_dd.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_second_branch_incl_length_of_lengths
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.second_branch_incl_length_of_lengths
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:01:18.013094+00:00
-- url     : https://prove2.me/theorems/dd5e0163-46ef-58c3-9d97-697662df4dc5
-- title:
--   Local Lattice Bases: second branch incl length of lengths
-- statement:
--   The Local Lattice Bases construction uses the second branch incl length of lengths property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/SecondBranchInclLengthOfLengths.lean#L53-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/SecondBranchInclLengthOfLengths.lean#L53-L53

import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_59.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeFormulaOfCharacterFinite
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.second_branch_incl_length_of_lengths (Tt : Formalism.L2.Forms.FormsTied D u) (hL : BranchLatticeLengths D u) : SecondBranchInclusionLength D u := by sorry
