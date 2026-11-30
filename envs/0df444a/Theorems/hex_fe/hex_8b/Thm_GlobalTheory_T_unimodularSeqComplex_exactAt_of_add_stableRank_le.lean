-- Prove2me | Theorems.hex_fe.hex_8b.Thm_GlobalTheory_T_unimodularSeqComplex_exactAt_of_add_stableRank_le
-- name    : GlobalTheory.T.unimodularSeqComplex_exactAt_of_add_stableRank_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:48:18.102583+00:00
-- url     : https://prove2.me/theorems/fe8b4085-7b50-574d-bdc6-f1c3d141fbc8
-- title:
--   T: unimodular Seq Complex exact At of add stable Rank le
-- statement:
--   The T construction uses the unimodular Seq Complex exact At of add stable Rank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/UnimodularSeqComplexExactAtOfAddStableRankLe.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/UnimodularSeqComplexExactAtOfAddStableRankLe.lean#L17-L20

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_ca.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtUnimodularSeqsOfAddStableRankLe
import Definitions.hex_22.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_UnimodularSeqComplexExactAtOfAddStableRankLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL

theorem GlobalTheory.T.unimodularSeqComplex_exactAt_of_add_stableRank_le : ∀ (R : Type) [CommRing R] (s : ℕ), StableRangeLe R s → ∀ m q : ℕ, q + s ≤ m → ExactAt (uniSeq R m) q := by sorry
