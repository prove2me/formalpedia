-- Prove2me | Theorems.hex_f8.hex_85.Thm_GlobalTheory_span_saturationIn
-- name    : GlobalTheory.span_saturationIn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T12:50:55.323372+00:00
-- url     : https://prove2.me/theorems/f8850396-6c66-5921-a1a1-528114406dbb
-- title:
--   Global Theory: span saturation In
-- statement:
--   The Global Theory construction uses the span saturation In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/MemSaturatedOrderIsoSubspaceSpanSymmApply.lean#L895-L897
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/MemSaturatedOrderIsoSubspaceSpanSymmApply.lean#L895-L897

import Mathlib
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped nonZeroDivisors Pointwise
open GlobalTheory
variable {R : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

theorem GlobalTheory.span_saturationIn {M N : Submodule R V} (h : N ≤ M) :
    Submodule.span K (saturationIn M N : Set V) = Submodule.span K (N : Set V) := by sorry
