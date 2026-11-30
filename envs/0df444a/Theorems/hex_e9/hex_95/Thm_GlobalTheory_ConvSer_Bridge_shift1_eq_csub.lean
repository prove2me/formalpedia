-- Prove2me | Theorems.hex_e9.hex_95.Thm_GlobalTheory_ConvSer_Bridge_shift1_eq_csub
-- name    : GlobalTheory.ConvSer.Bridge.shift1_eq_csub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:54:38.391932+00:00
-- url     : https://prove2.me/theorems/e9952ade-4910-4b68-bf0e-755478963560
-- title:
--   Bridge: shift1 eq csub
-- statement:
--   The Bridge construction uses the shift1 eq csub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConvergentSubstOneVariableAndFormalAgreement.lean#L54-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConvergentSubstOneVariableAndFormalAgreement.lean#L54-L88

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_d0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConvergentSubstOneVariableAndFormalAgreement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.Bridge
variable {K : Type} [NormedField K]

theorem GlobalTheory.ConvSer.Bridge.shift1_eq_csub (F : MvPowerSeries (Fin 2) K) (y : K) :
    shift1 F y = csub (![PowerSeries.X, PowerSeries.C y] : Fin 2 → MvPowerSeries Unit K) F := by sorry
