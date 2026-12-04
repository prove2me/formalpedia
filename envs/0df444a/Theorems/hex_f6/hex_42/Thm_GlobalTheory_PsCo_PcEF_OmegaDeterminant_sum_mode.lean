-- Prove2me | Theorems.hex_f6.hex_42.Thm_GlobalTheory_PsCo_PcEF_OmegaDeterminant_sum_mode
-- name    : GlobalTheory.PsCo.PcEF.OmegaDeterminant.sum_mode
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:59:02.712479+00:00
-- url     : https://prove2.me/theorems/f642f35a-d3b3-515b-b59a-99eee7889837
-- title:
--   Omega Determinant: sum mode
-- statement:
--   The Omega Determinant construction uses the sum mode property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModeMatrixDetEqAdjointDet.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModeMatrixDetEqAdjointDet.lean#L54-L57

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_93.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModeMatrixDetEqAdjointDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Matrix
open GlobalTheory.PsCo.Pc1 (Mat Poly ev OmP Mode dM dZ barM sg)
open ReciprocityTheory.ChartRestriction.DS.TRGap (physDet IsPhys)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.OmegaDeterminant
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.OmegaDeterminant.sum_mode (ε : Fin n → Bool) (f : Fin n × Fin n → ℂ) :
    ∑ y : Mode ε, f y.1 = ∑ j, ∑ b, if ε j = true ∧ ε b = false then f (j, b) else 0 := by sorry
