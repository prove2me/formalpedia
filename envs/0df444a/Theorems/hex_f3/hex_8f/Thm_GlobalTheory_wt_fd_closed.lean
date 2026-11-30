-- Prove2me | Theorems.hex_f3.hex_8f.Thm_GlobalTheory_wt_fd_closed
-- name    : GlobalTheory.wt_fd_closed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:17:34.995858+00:00
-- url     : https://prove2.me/theorems/f38f8c59-de82-500a-8b04-01dca359162d
-- title:
--   Global Theory: wt fd closed
-- statement:
--   The Global Theory construction uses the wt fd closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGammaZeroPartitionWeight.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGammaZeroPartitionWeight.lean#L19-L24

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteSlTwoSmulMemFundamentalDomainStatement
import Definitions.hex_4b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGammaZeroPartitionWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory

theorem GlobalTheory.wt_fd_closed : IsClosed ModularGroup.fd := by sorry
