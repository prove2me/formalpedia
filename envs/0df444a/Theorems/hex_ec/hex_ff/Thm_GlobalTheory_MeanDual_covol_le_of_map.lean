-- Prove2me | Theorems.hex_ec.hex_ff.Thm_GlobalTheory_MeanDual_covol_le_of_map
-- name    : GlobalTheory.MeanDual.covol_le_of_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:43:17.55308+00:00
-- url     : https://prove2.me/theorems/ecff6146-1f1a-5900-b7d1-4d2079b10531
-- title:
--   Mean Dual: covol le of map
-- statement:
--   The Mean Dual construction uses the covol le of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanTraceFormDualLattice.lean#L180-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanTraceFormDualLattice.lean#L180-L204

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_53.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetMatrixSandwichLinearMapStatement
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDualStatement
import Definitions.hex_da.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTransposeStatement
import Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLattice
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
open GlobalTheory GlobalTheory.MeanDual

theorem GlobalTheory.MeanDual.covol_le_of_map {G : Type} [Mul G] [MeasurableSpace G] (Γ Γ' : Set G) (μ : Measure G) (U : Set G)
    (hU : MeasurableSet U) (φ : G → G) (hφ : MeasurePreserving φ (μ.restrict U) (μ.restrict U))
    (hφU : ∀ x ∈ U, φ x ∈ U) (f f' : G → ENNReal) (hf : ∀ x ∈ U, f x = f' (φ x))
    (hm : Measurable (U.indicator f'))
    (hΓ : ∀ γ' ∈ Γ', ∃ γ ∈ Γ, ∀ x ∈ U, γ * x ∈ U ∧ φ (γ * x) = γ' * φ x) :
    covol Γ (μ.withDensity f) U ≤ covol Γ' (μ.withDensity f') U := by sorry
