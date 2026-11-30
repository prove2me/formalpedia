-- Prove2me | Theorems.hex_de.hex_32.Thm_GlobalTheory_PerpModulus_det_restrict_mul
-- name    : GlobalTheory.PerpModulus.det_restrict_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:27:08.788975+00:00
-- url     : https://prove2.me/theorems/de329cc4-2bfa-589b-a7af-f0bf9fc0cee3
-- title:
--   Perp Modulus: det restrict mul
-- statement:
--   The Perp Modulus construction uses the det restrict mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SignedFormOrthogonalFinrankDetUnitary.lean#L144-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SignedFormOrthogonalFinrankDetUnitary.lean#L144-L156

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_a3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedFormOrthogonalFinrankDetUnitary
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.PerpModulus
open GlobalTheory.FlagLeviGroup
open scoped ComplexOrder
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.PerpModulus.det_restrict_mul (m : Formalism.REAL.UJ ε) (V : Submodule ℂ (Fin n → ℂ))
    (h1 : ∀ y ∈ V, toLin' (uMat m) y ∈ V) (h2 : ∀ y ∈ V, toLin' (uMat m⁻¹) y ∈ V) :
    LinearMap.det ((toLin' (uMat m)).restrict h1) *
      LinearMap.det ((toLin' (uMat m⁻¹)).restrict h2) = 1 := by sorry
