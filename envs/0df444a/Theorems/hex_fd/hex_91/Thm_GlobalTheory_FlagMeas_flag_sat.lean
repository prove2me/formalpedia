-- Prove2me | Theorems.hex_fd.hex_91.Thm_GlobalTheory_FlagMeas_flag_sat
-- name    : GlobalTheory.FlagMeas.flag_sat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:22:13.754146+00:00
-- url     : https://prove2.me/theorems/fd913b23-39f2-5ab9-aeb2-76817a7ac581
-- title:
--   Flag Meas: flag sat
-- statement:
--   The Flag Meas construction uses the flag sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHasFlag.lean#L445-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHasFlag.lean#L445-L454

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas

theorem GlobalTheory.FlagMeas.flag_sat (I : AutInst) (x : I.GA) {a : ℕ} {S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)}
    {τ : Fin a → ℝ} (h : HasFlag I x S τ) (i : Fin (a + 1)) : IsSat (rho I x) (lamX I x) (S i) := by sorry
