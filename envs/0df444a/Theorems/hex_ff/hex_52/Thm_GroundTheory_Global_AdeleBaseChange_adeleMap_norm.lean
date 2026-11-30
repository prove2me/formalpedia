-- Prove2me | Theorems.hex_ff.hex_52.Thm_GroundTheory_Global_AdeleBaseChange_adeleMap_norm
-- name    : GroundTheory.Global.AdeleBaseChange.adeleMap_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:31.956927+00:00
-- url     : https://prove2.me/theorems/ff527503-bdba-505c-84c5-1cbb89111766
-- title:
--   Adele Base Change: adele Map norm
-- statement:
--   The Adele Base Change construction uses the adele Map norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Action.lean#L72-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Action.lean#L72-L103

import Mathlib
import Definitions.hex_02.hex_1e.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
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
open IsDedekindDomain NumberField Topology AdeleBaseChange
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.AdeleBaseChange
variable [IsGalois K L]

theorem GroundTheory.Global.AdeleBaseChange.adeleMap_norm (y : 𝔸[L]) :
    adeleMap K L (Algebra.norm 𝔸[K] y) = ∏ σ : L ≃ₐ[K] L, σ • y := by sorry
