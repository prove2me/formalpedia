-- Prove2me | Theorems.hex_fe.hex_2e.Thm_GlobalTheory_WhitBump_Shear_det_eq_one_of_isNilpotent_sub_one
-- name    : GlobalTheory.WhitBump.Shear.det_eq_one_of_isNilpotent_sub_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:31.492178+00:00
-- url     : https://prove2.me/theorems/fe2eab0e-03f3-5315-ad89-bc171eb47880
-- title:
--   Shear: det eq one of is Nilpotent sub one
-- statement:
--   The Shear construction uses the det eq one of is Nilpotent sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentTranslationMeasurePreserving.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentTranslationMeasurePreserving.lean#L10-L25

import Mathlib
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_79.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentTranslationMeasurePreserving
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WhitBump GlobalTheory.WhitBump.Shear

theorem GlobalTheory.WhitBump.Shear.det_eq_one_of_isNilpotent_sub_one {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f : V →ₗ[ℝ] V) (hf : IsNilpotent (f - 1)) : LinearMap.det f = 1 := by sorry
