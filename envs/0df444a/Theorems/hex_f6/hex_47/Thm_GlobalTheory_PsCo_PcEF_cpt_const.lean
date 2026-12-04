-- Prove2me | Theorems.hex_f6.hex_47.Thm_GlobalTheory_PsCo_PcEF_cpt_const
-- name    : GlobalTheory.PsCo.PcEF.cpt_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:40.482012+00:00
-- url     : https://prove2.me/theorems/f647fbc8-1a78-506f-a8f8-02c350196e33
-- title:
--   Pc EF: cpt const
-- statement:
--   The Pc EF construction uses the cpt const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactDiscreteSeriesOwnType.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactDiscreteSeriesOwnType.lean#L15-L24

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_41.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactDiscreteSeriesOwnType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.cpt_const {ε : Fin n → Bool} (h : pOf ε = 0 ∨ qOf ε = 0) (a b : Fin n) : ε a = ε b := by sorry
