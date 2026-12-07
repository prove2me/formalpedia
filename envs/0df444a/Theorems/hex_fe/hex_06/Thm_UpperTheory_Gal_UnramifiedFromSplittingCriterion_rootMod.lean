-- Prove2me | Theorems.hex_fe.hex_06.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_rootMod
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.rootMod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:59:26.183574+00:00
-- url     : https://prove2.me/theorems/fe06e5f5-bcc0-52d2-88fd-015552854e36
-- title:
--   Unramified From Splitting Criterion: root Mod
-- statement:
--   The Unramified From Splitting Criterion construction uses the root Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/RootMod.lean#L58-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/RootMod.lean#L58-L111

import Mathlib
import Definitions.hex_b7.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertiaGenAlt
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_cc.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_RootMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
open UpperTheory.Gal.UnramifiedFromSplittingCriterion

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.rootMod :
    RootMod := by sorry
