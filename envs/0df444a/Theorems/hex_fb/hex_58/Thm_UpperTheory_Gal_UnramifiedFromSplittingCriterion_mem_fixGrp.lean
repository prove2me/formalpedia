-- Prove2me | Theorems.hex_fb.hex_58.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_mem_fixGrp
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.mem_fixGrp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:48:33.643306+00:00
-- url     : https://prove2.me/theorems/fb580b4f-9ca4-587e-bab8-e36eb849892e
-- title:
--   Unramified From Splitting Criterion: mem fix Grp
-- statement:
--   The Unramified From Splitting Criterion construction uses the mem fix Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/NumberField.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/NumberField.lean#L23-L24

import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_9c.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CyclicBaseChangeC
import Definitions.hex_d0.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_NumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
open UpperTheory UpperTheory.Gal UpperTheory.Gal.UnramifiedFromSplittingCriterion

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.mem_fixGrp {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {K : Type} [Field K] [Algebra K Ω] {g : G F Ω} :
    g ∈ fixGrp F Ω K ↔ Fixes K g := by sorry
