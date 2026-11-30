-- Prove2me | Theorems.hex_e9.hex_db.Thm_GlobalTheory_LatVecPair_ideal_eq_of_inv
-- name    : GlobalTheory.LatVecPair.ideal_eq_of_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:26:53.937662+00:00
-- url     : https://prove2.me/theorems/e9db9ced-4882-5686-815d-9eeda2281b10
-- title:
--   Lat Vec Pair: ideal eq of inv
-- statement:
--   The Lat Vec Pair construction uses the ideal eq of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L24-L31

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVecPair
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.LatVecPair.ideal_eq_of_inv {𝔞 𝔟 : Ideal (𝓞 E)} (ha : 𝔞 ≠ ⊥) (hb : 𝔟 ≠ ⊥)
    (h : ∀ c : E, (∀ t ∈ 𝔟, (t : E) * c ∈ (algebraMap (𝓞 E) E).range) ↔
      ∀ t ∈ 𝔞, (t : E) * c ∈ (algebraMap (𝓞 E) E).range) : 𝔞 = 𝔟 := by sorry
