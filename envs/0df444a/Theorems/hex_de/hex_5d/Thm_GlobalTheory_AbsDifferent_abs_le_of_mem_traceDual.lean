-- Prove2me | Theorems.hex_de.hex_5d.Thm_GlobalTheory_AbsDifferent_abs_le_of_mem_traceDual
-- name    : GlobalTheory.AbsDifferent.abs_le_of_mem_traceDual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:32:09.437249+00:00
-- url     : https://prove2.me/theorems/de5d91ef-21b4-560b-92a7-126153da0823
-- title:
--   Abs Different: abs le of mem trace Dual
-- statement:
--   The Abs Different construction uses the abs le of mem trace Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentValuationBound.lean#L196-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentValuationBound.lean#L196-L211

import Mathlib
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.AbsDifferent
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] {w : AbsoluteValue K ℝ}
variable (hw : IsNonarchimedean w) (φ : E →+* K)
include hw

theorem GlobalTheory.AbsDifferent.abs_le_of_mem_traceDual {m : ℝ} (hm : 0 ≤ m) (h : ∀ k, w (φ ((integralBasis E).traceDual k)) ≤ m)
    {c : E} (hc : c ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 E) E)) : w (φ c) ≤ m := by sorry
