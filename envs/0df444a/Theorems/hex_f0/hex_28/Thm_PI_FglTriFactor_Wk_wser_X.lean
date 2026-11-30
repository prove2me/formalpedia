-- Prove2me | Theorems.hex_f0.hex_28.Thm_PI_FglTriFactor_Wk_wser_X
-- name    : PI.FglTriFactor.Wk.wser_X
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:26:28.154781+00:00
-- url     : https://prove2.me/theorems/f028f3d8-78aa-46c7-b4a4-31450fc259d9
-- title:
--   Wk: wser X
-- statement:
--   The Wk construction uses the wser X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalGroupTriangles/LiftedThirdRootSubXZeroNeZero.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalGroupTriangles/LiftedThirdRootSubXZeroNeZero.lean#L13-L17

import Mathlib
import Definitions.hex_c0.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupTriangles_PairSubstXZero
import Definitions.hex_18.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdditiveIntegralGroups_FormalGroupLawExists
import Definitions.hex_e4.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupTriangles_LiftedThirdRootSubXZeroNeZero
import Theorems.hex_45.hex_f9.Thm_PI_AddIntG_Wk_mem_SerS
import Theorems.hex_dd.hex_5f.Thm_PI_AddIntG_Wk_mvsubst_mem_SerS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FglTriFactor PI.FglTriFactor.Wk
open PI.AddIntG.Wk (SerS mem_SerS mvsubst_mem_SerS lam nu wser wv Z3)
variable {p : ℕ} [Fact p.Prime]

theorem PI.FglTriFactor.Wk.wser_X {τ : Type*} (wq : PowerSeries ℂ_[p]) (i : τ) :
    PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries τ ℂ_[p]) (wser wq) =
      (MvPowerSeries.X i) ^ 3 * PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries τ ℂ_[p]) wq := by sorry
