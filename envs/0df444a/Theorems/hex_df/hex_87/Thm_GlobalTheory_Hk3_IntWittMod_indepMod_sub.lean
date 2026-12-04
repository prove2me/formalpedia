-- Prove2me | Theorems.hex_df.hex_87.Thm_GlobalTheory_Hk3_IntWittMod_indepMod_sub
-- name    : GlobalTheory.Hk3.IntWittMod.indepMod_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:06:15.700488+00:00
-- url     : https://prove2.me/theorems/df87ef9b-eab9-5ef2-adbd-c608459bcc88
-- title:
--   Int Witt Mod: indep Mod sub
-- statement:
--   The Int Witt Mod construction uses the indep Mod sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralWittTheoremModUniformizerPow.lean#L81-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralWittTheoremModUniformizerPow.lean#L81-L97

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_f9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWittUnitaryModUniformizerStatement
import Definitions.hex_5b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGroupHenselStepFamiliesStatement
import Definitions.hex_f3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWittTheoremModUniformizerPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.IntWittMod
open Matrix GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.IntWittMod.indepMod_sub {ϖ : L} {ι : Type} [Fintype ι] {n : ℕ} {z : ι → Fin n → L} (hz : IndepMod ϖ z)
    (p : ι → Prop) [DecidablePred p] : IndepMod ϖ (fun i : {i // p i} => z i.1) := by sorry
