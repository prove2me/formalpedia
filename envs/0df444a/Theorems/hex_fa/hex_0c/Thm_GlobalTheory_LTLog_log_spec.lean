-- Prove2me | Theorems.hex_fa.hex_0c.Thm_GlobalTheory_LTLog_log_spec
-- name    : GlobalTheory.LTLog.log_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:24:18.736288+00:00
-- url     : https://prove2.me/theorems/fa0c66fc-bf90-59cd-9c48-26d17763fe56
-- title:
--   LTLog: log spec
-- statement:
--   The LTLog construction uses the log spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L41-L46

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LTLog
open MvPowerSeries GroundTheory.LocalField.FormalGroup
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
  (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
variable (hπ : Irreducible π) {f g : PowerSeries A} (hf : IsLubinTateSeries π f)
  (hg : IsLubinTateSeries π g)

theorem GlobalTheory.LTLog.log_spec : (2 : ℕ∞) ≤ order ((log K hπ hf - PowerSeries.X : PowerSeries K) :
      MvPowerSeries Unit K) ∧
    PowerSeries.subst (log K hπ hf) (PowerSeries.C (algebraMap A K π) * PowerSeries.X) =
      subst (substEach (PowerSeries.map (algebraMap A K) f)) (log K hπ hf) := by sorry
