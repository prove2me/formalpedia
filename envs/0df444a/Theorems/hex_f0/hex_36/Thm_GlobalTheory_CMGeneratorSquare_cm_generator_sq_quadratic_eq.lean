-- Prove2me | Theorems.hex_f0.hex_36.Thm_GlobalTheory_CMGeneratorSquare_cm_generator_sq_quadratic_eq
-- name    : GlobalTheory.CMGeneratorSquare.cm_generator_sq_quadratic_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:04:31.843794+00:00
-- url     : https://prove2.me/theorems/f036aa47-a662-541b-a809-52c59762246b
-- title:
--   CMGenerator Square: cm generator sq quadratic eq
-- statement:
--   The CMGenerator Square construction uses the cm generator sq quadratic eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmGeneratorSqQuadraticEq.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmGeneratorSqQuadraticEq.lean#L9-L24

import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_1b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmGeneratorSqQuadraticEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CMGeneratorSquare
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CMGeneratorSquare.cm_generator_sq_quadratic_eq (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) :
    H.w0 * H.w0 = H.w0 - (((H.d + 1) / 4 : ℕ) : 𝓞 E) := by sorry
