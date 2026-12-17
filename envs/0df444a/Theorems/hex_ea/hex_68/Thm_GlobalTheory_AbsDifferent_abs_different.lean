-- Prove2me | Theorems.hex_ea.hex_68.Thm_GlobalTheory_AbsDifferent_abs_different
-- name    : GlobalTheory.AbsDifferent.abs_different
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:31:51.790418+00:00
-- url     : https://prove2.me/theorems/ea688a1d-7945-503b-a0f8-5ac1ee7eb3b9
-- title:
--   Abs Different: abs different
-- statement:
--   The Abs Different construction uses the abs different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentValuationBound.lean#L134-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentValuationBound.lean#L134-L192

import Mathlib
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.AbsDifferent.abs_different [IsGalois ℚ E] {p : ℕ} (hp : p.Prime) (hp1 : w (p : K) < 1) :
    (∀ d ∈ differentIdeal ℤ (𝓞 E), w (φ (algebraMap (𝓞 E) E d)) ≤ w (p : K) ^ GlobalTheory.ShFam.Pad.vDiff E p) ∧
    ∃ d ∈ differentIdeal ℤ (𝓞 E), w (φ (algebraMap (𝓞 E) E d)) = w (p : K) ^ GlobalTheory.ShFam.Pad.vDiff E p := by sorry
