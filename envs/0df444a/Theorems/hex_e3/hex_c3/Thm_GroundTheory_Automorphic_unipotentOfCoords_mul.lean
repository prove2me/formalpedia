-- Prove2me | Theorems.hex_e3.hex_c3.Thm_GroundTheory_Automorphic_unipotentOfCoords_mul
-- name    : GroundTheory.Automorphic.unipotentOfCoords_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:45:32.741739+00:00
-- url     : https://prove2.me/theorems/e3c3be35-bbbf-5276-8134-d1f272ad8fc9
-- title:
--   Automorphic: unipotent Of Coords mul
-- statement:
--   The Automorphic construction uses the unipotent Of Coords mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L213-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L213-L222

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

theorem GroundTheory.Automorphic.unipotentOfCoords_mul (v w : StrictUpperIndex n → 𝕜) :
    unipotentOfCoords v * unipotentOfCoords w =
      unipotentOfCoords (v + w + strictUpperCoords (strictUpperMatrix v * strictUpperMatrix w)) := by sorry
