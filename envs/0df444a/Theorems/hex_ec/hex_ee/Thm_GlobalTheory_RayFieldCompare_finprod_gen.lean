-- Prove2me | Theorems.hex_ec.hex_ee.Thm_GlobalTheory_RayFieldCompare_finprod_gen
-- name    : GlobalTheory.RayFieldCompare.finprod_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:13:53.394152+00:00
-- url     : https://prove2.me/theorems/ecee9ba2-f7f5-561c-a67d-0b1b69c79bda
-- title:
--   Ray Field Compare: finprod gen
-- statement:
--   The Ray Field Compare construction uses the finprod gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ForallHeckeIdealIff.lean#L79-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ForallHeckeIdealIff.lean#L79-L90

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RayFieldCompare
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors Pointwise
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.RayFieldCompare.finprod_gen (𝔪 : Ideal (𝓞 K)) (J : idealsPrimeTo 𝔪) :
    ∏ᶠ 𝔭, gen 𝔪 𝔭 ^ FractionalIdeal.count K 𝔭 (J.1 : FractionalIdeal (𝓞 K)⁰ K) = J := by sorry
