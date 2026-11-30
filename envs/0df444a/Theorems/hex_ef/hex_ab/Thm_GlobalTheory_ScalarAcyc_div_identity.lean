-- Prove2me | Theorems.hex_ef.hex_ab.Thm_GlobalTheory_ScalarAcyc_div_identity
-- name    : GlobalTheory.ScalarAcyc.div_identity
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:04:24.824159+00:00
-- url     : https://prove2.me/theorems/efabb94f-557e-5460-a47f-ec4ce2d4af10
-- title:
--   Scalar Acyc: div identity
-- statement:
--   The Scalar Acyc construction uses the div identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicMetricSectionBound.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicMetricSectionBound.lean#L40-L48

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_4a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodTorusFlatCoordsInverse
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainOfIsLat
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFderivApplyEqZeroOfPeriodic
import Definitions.hex_e5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfSetIntegralFundamentalDomainEqZero
import Definitions.hex_9a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTwoImQuadNonneg
import Definitions.hex_65.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10OfRealEqMulLog
import Definitions.hex_a6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicMetricSectionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ScalarAcyc

theorem GlobalTheory.ScalarAcyc.div_identity {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (H : (Fin g → ℂ) → ℝ)
    (hH : ContDiff ℝ ∞ H) (hHpos : ∀ z, 0 < H z) (u : (Fin g → ℂ) → ℂ) (hu : ContDiff ℝ ∞ u)
    (z : Fin g → ℂ) :
    ∑ a, d10 (fun z' => (H z' : ℂ) * starRingEnd ℂ (u z') * ∑ c, G a c * d01 u z' (ev c)) z (ev a) =
      (H z : ℂ) * starRingEnd ℂ (u z) * (∑ a, ∑ c, G a c *
        (d10 (fun z' => d01 u z' (ev c)) z (ev a) +
          d10 (fun z' => (Real.log (H z') : ℂ)) z (ev a) * d01 u z (ev c))) +
      (H z : ℂ) * ∑ a, ∑ c, G a c * (starRingEnd ℂ (d01 u z (ev a)) * d01 u z (ev c)) := by sorry
