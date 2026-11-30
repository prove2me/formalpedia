-- Prove2me | Theorems.hex_f0.hex_22.Thm_GlobalTheory_St_G_TypePrimeProduct_isUnit_natCast_of_not_mem
-- name    : GlobalTheory.St.G.TypePrimeProduct.isUnit_natCast_of_not_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:17:27.907235+00:00
-- url     : https://prove2.me/theorems/f02290e3-dc40-5139-a175-7cadd331bf26
-- title:
--   Type Prime Product: is Unit nat Cast of not mem
-- statement:
--   The Type Prime Product construction uses the is Unit nat Cast of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UniformiserProductTypePrimes.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UniformiserProductTypePrimes.lean#L24-L30

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_e7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UniformiserProductTypePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.TypePrimeProduct

theorem GlobalTheory.St.G.TypePrimeProduct.isUnit_natCast_of_not_mem (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (q : ℕ) (hq : (q : 𝓞 F) ∉ v.asIdeal) :
    IsUnit ((q : ℕ) : v.adicCompletionIntegers F) := by sorry
