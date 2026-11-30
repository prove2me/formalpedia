-- Prove2me | Theorems.hex_f2.hex_58.Thm_GlobalTheory_CellDec_NA_isInvInvariant
-- name    : GlobalTheory.CellDec.NA_isInvInvariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:41:14.920172+00:00
-- url     : https://prove2.me/theorems/f2582c05-6f4d-5104-a041-6ffdbb197b7d
-- title:
--   Cell Dec: NA is Inv Invariant
-- statement:
--   The Cell Dec construction uses the NA is Inv Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HaarMeasureInverseInvariant.lean#L201-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HaarMeasureInverseInvariant.lean#L201-L266

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_9f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HaarMeasureInverseInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CellDec
open GlobalTheory.CellDec.Unimod

theorem GlobalTheory.CellDec.NA_isInvInvariant : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) [MeasurableSpace (GA E n)]
    [BorelSpace (GA E n)] (ν : Measure (GlobalTheory.CellDec.NA E n)) [ν.IsHaarMeasure], ν.IsInvInvariant := by sorry
