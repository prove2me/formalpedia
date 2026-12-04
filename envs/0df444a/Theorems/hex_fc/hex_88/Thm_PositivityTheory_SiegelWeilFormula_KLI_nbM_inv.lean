-- Prove2me | Theorems.hex_fc.hex_88.Thm_PositivityTheory_SiegelWeilFormula_KLI_nbM_inv
-- name    : PositivityTheory.SiegelWeilFormula.KLI.nbM_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:01:44.298175+00:00
-- url     : https://prove2.me/theorems/fc88a367-68c5-5674-b792-6ed1c0b15ee3
-- title:
--   KLI: nb M inv
-- statement:
--   The KLI construction uses the nb M inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/LowerLeftBlockLeviUnipotent.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/LowerLeftBlockLeviUnipotent.lean#L22-L26

import Definitions.hex_90.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_VacUnique
import Definitions.hex_44.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_EqZeroOfEvalReal
import Definitions.hex_10.hex_b8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LowerLeftBlockLeviUnipotent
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
variable {sg : ℤˣ} {L : LOp m n}

theorem PositivityTheory.SiegelWeilFormula.KLI.nbM_inv (c : Matrix (Fin n) (Fin n) ℂ) : (nbM c)⁻¹ = nbM (-c) := by sorry
