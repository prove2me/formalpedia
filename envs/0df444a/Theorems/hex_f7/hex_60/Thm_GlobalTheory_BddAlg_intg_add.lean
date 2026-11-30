-- Prove2me | Theorems.hex_f7.hex_60.Thm_GlobalTheory_BddAlg_intg_add
-- name    : GlobalTheory.BddAlg.intg_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:39:52.867901+00:00
-- url     : https://prove2.me/theorems/f7607d40-3e88-4cda-9be2-2ac31a9b8b6d
-- title:
--   Bdd Alg: intg add
-- statement:
--   The Bdd Alg construction uses the intg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L44-L46

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.BddAlg
variable {K : Type} [NormedField K] [IsUltrametricDist K] {σ : Type}

theorem GlobalTheory.BddAlg.intg_add {S T : MvPowerSeries σ K} (h : Intg S) (h' : Intg T) : Intg (S + T) := by sorry
