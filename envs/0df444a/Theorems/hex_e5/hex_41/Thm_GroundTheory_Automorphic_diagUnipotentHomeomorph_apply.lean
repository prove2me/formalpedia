-- Prove2me | Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
-- name    : GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:03:16.389192+00:00
-- url     : https://prove2.me/theorems/e54112df-5722-4847-ada3-b6565a258d0b
-- title:
--   Automorphic: diag Unipotent Homeomorph apply
-- statement:
--   The Automorphic construction uses the diag Unipotent Homeomorph apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L421-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L421-L423

import Mathlib
import Definitions.hex_43.hex_55.Def_GroundTheory_AutomorphicForms_RealGroups
import Definitions.hex_56.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StrictlyUpperRank
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set
open scoped ComplexOrder NNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [WellFoundedLT n] [LocallyFiniteOrderBot n]

theorem GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
    (p : diagPosSubgroup n 𝕜 × upperUnipotentSubgroup n 𝕜) :
    diagUnipotentHomeomorph p = diagUnipotentMul p := by sorry

attribute [defeq] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
