-- Prove2me | Theorems.hex_e6.hex_ee.Thm_GlobalTheory_ScalarAcyc_vanish
-- name    : GlobalTheory.ScalarAcyc.vanish
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:04:32.481059+00:00
-- url     : https://prove2.me/theorems/e6ee3a07-ab9d-50a5-adab-78ae72272470
-- title:
--   Scalar Acyc: vanish
-- statement:
--   The Scalar Acyc construction uses the vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicMetricSectionBound.lean#L98-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicMetricSectionBound.lean#L98-L218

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

theorem GlobalTheory.ScalarAcyc.vanish : ∀ {g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) (hT : GlobalTheory.IsSiegel T)
    (M : Submodule ℤ (Fl g)) (hM : IsLat M) (H : (Fin g → ℂ) → ℝ) (hH : ContDiff ℝ ∞ H)
    (hHpos : ∀ z, 0 < H z) (u : (Fin g → ℂ) → ℂ) (hu : ContDiff ℝ ∞ u)
    (J : Fl g → (Fin g → ℂ) → ℂ) (hu_per : ∀ l ∈ M, ∀ z, u (z + per T l) = J l z * u z)
    (hdu_per : ∀ l ∈ M, ∀ z c, d01 u (z + per T l) (ev c) = J l z * d01 u z (ev c))
    (hH_per : ∀ l ∈ M, ∀ z, H (z + per T l) * ‖J l z‖ ^ 2 = H z) (k : ℝ) (hk : 0 < k)
    (heq : ∀ z, ∑ a, ∑ c, ((2 : ℂ) • T.map fun t => (t.im : ℂ)) a c *
      (d10 (fun z' => d01 u z' (ev c)) z (ev a) +
        d10 (fun z' => (Real.log (H z') : ℂ)) z (ev a) * d01 u z (ev c)) = k * u z),
    ∀ z, u z = 0 := by sorry
