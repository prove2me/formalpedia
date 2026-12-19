-- Prove2me | Theorems.hex_f0.hex_6b.Thm_GlobalTheory_T_support_subscheme_embedding
-- name    : GlobalTheory.T.support_subscheme_embedding
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:31:52.525992+00:00
-- url     : https://prove2.me/theorems/f06bb8b7-7bc7-5ff4-8ce5-3da0c7e02938
-- title:
--   T: support subscheme embedding
-- statement:
--   The T construction uses the support subscheme embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportSubschemeEmbeddingStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportSubschemeEmbeddingStatement.lean#L8-L9

import Mathlib
import Definitions.hex_88.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportSubschemeEmbedding
import Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_b2.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportSubschemeEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.Exponents
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.support_subscheme_embedding : Ysupp.SubEmbedding := by sorry
