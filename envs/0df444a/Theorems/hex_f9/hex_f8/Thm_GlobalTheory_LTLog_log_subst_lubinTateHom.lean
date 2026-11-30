-- Prove2me | Theorems.hex_f9.hex_f8.Thm_GlobalTheory_LTLog_log_subst_lubinTateHom
-- name    : GlobalTheory.LTLog.log_subst_lubinTateHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:25:49.798131+00:00
-- url     : https://prove2.me/theorems/f9f8cc4a-9d3c-4521-a6ab-7c57d08af0b4
-- title:
--   LTLog: log subst lubin Tate Hom
-- statement:
--   The LTLog construction uses the log subst lubin Tate Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L102-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L102-L133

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
variable [Finite (IsLocalRing.ResidueField A)]

theorem GlobalTheory.LTLog.log_subst_lubinTateHom (a : A) :
    PowerSeries.subst (PowerSeries.map (algebraMap A K) (lubinTateHom hπ hf hg a).toPowerSeries)
        (log K hπ hf) = PowerSeries.C (algebraMap A K a) * log K hπ hg := by sorry
