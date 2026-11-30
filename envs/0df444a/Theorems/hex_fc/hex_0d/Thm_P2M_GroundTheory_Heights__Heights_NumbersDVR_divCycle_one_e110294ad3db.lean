-- Prove2me | Theorems.hex_fc.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_divCycle_one_e110294ad3db
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_divCycle_one_e110294ad3db
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:55:47.068185+00:00
-- url     : https://prove2.me/theorems/fc0d3edd-59af-46f1-ac8a-767ae2726083
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR div Cycle one e110294ad3db: P2 M Ground Theory Heights  Heights Numbers DVR div Cycle one e110294ad3db
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR div Cycle one e110294ad3db construction uses the P2 M Ground Theory Heights  Heights Numbers DVR div Cycle one e110294ad3db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/Objects.lean#L142-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/Objects.lean#L142-L150

import Mathlib
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_divCycle_one_e110294ad3db {R : Type*} [CommRing R] (P : Ideal (MRing ι R)) (W : Ideal (MRing ι R)) :
    divCycle P 1 W = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«divCycle_one» := P2M_GroundTheory_Heights__Heights_NumbersDVR_divCycle_one_e110294ad3db
