-- Prove2me | Theorems.hex_f7.hex_70.Thm_GroundTheory_Global_Modulus_classGroupEquiv_mk
-- name    : GroundTheory.Global.Modulus.classGroupEquiv_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:49:04.730483+00:00
-- url     : https://prove2.me/theorems/f770cc00-2cbb-51cc-bd04-288734f7f042
-- title:
--   Modulus: class Group Equiv mk
-- statement:
--   The Modulus construction uses the class Group Equiv mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L165-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L165-L167

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_de.hex_a0.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Unramified
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]
open GroundTheory.Global.Modulus

theorem GroundTheory.Global.Modulus.classGroupEquiv_mk (I : (one : Modulus K).coprimeIdeals) :
    classGroupEquiv (QuotientGroup.mk I) = ClassGroup.mk K (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by sorry
