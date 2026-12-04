-- Prove2me | Theorems.hex_db.hex_f5.Thm_P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_eaf5b0f26355
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_eaf5b0f26355
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:53:14.12949+00:00
-- url     : https://prove2.me/theorems/dbf569f8-a883-576d-b7cf-230529bb97cb
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul eaf5b0f26355: P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul eaf5b0f26355
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul eaf5b0f26355 construction uses the P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul eaf5b0f26355 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/MobJJDiag.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/MobJJDiag.lean#L19-L21

import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
import Definitions.hex_fc.hex_bc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_MobJJDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_eaf5b0f26355 (M N : M2 n) : (M * N).toBlocks₁₂ = M.toBlocks₁₁ * N.toBlocks₁₂ + M.toBlocks₁₂ * N.toBlocks₂₂ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KLI».«toBlocks₁₂_mul» := P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_eaf5b0f26355
