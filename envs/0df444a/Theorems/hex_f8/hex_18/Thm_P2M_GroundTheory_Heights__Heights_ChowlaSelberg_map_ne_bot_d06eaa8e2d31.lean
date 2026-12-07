-- Prove2me | Theorems.hex_f8.hex_18.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_map_ne_bot_d06eaa8e2d31
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_map_ne_bot_d06eaa8e2d31
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:13.805743+00:00
-- url     : https://prove2.me/theorems/f818e10d-1c64-58c6-b3f8-671495019831
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg map ne bot d06eaa8e2d31: P2 M Ground Theory Heights  Heights Chowla Selberg map ne bot d06eaa8e2d31
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg map ne bot d06eaa8e2d31 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg map ne bot d06eaa8e2d31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdeal.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdeal.lean#L29-L35

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_4c.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealField
import Definitions.hex_51.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrimes
import Definitions.hex_37.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrincipal
import Definitions.hex_38.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdeal
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_map_ne_bot_d06eaa8e2d31 {F : Type} [Field F] [NumberField F] (ι : K →+* F) (𝔞 : (Ideal (𝓞 K))⁰) (n : ℕ) :
    Ideal.map (RingOfIntegers.mapRingHom ι) (𝔞 : Ideal (𝓞 K)) ^ n ≠ ⊥ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«map_ne_bot» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_map_ne_bot_d06eaa8e2d31
