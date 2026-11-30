-- Prove2me | Theorems.hex_ff.hex_1a.Thm_GlobalTheory_ThBe0_Inhab_coeff_zero_logF
-- name    : GlobalTheory.ThBe0.Inhab.coeff_zero_logF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:58:24.845135+00:00
-- url     : https://prove2.me/theorems/ff1a8273-321c-586f-b59b-fd35613af2cf
-- title:
--   Inhab: coeff zero log F
-- statement:
--   The Inhab construction uses the coeff zero log F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HasSubstPairPadicComplexOfConstantCoeffZero.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HasSubstPairPadicComplexOfConstantCoeffZero.lean#L41-L44

import Mathlib
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Definitions.hex_97.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvNegLogMvMul
import Definitions.hex_7b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasSubstPairPadicComplexOfConstantCoeffZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThBe0 GlobalTheory.ThBe0.Inhab
open MvPowerSeries Formalism.FG.InjVAux GlobalTheory.SubringSeries Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric GlobalTheory.ThBe0
variable {l : ℕ} [hl : Fact l.Prime] {κ : Type}

theorem GlobalTheory.ThBe0.Inhab.coeff_zero_logF : PowerSeries.coeff 0 (logF l) = 0 := by sorry
