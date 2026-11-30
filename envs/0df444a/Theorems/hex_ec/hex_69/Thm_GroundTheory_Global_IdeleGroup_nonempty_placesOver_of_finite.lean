-- Prove2me | Theorems.hex_ec.hex_69.Thm_GroundTheory_Global_IdeleGroup_nonempty_placesOver_of_finite
-- name    : GroundTheory.Global.IdeleGroup.nonempty_placesOver_of_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:51:28.512056+00:00
-- url     : https://prove2.me/theorems/ec6980a5-1e53-533f-b174-ebf9029098e4
-- title:
--   Idele Group: nonempty places Over of finite
-- statement:
--   The Idele Group construction uses the nonempty places Over of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleHerbrand.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleHerbrand.lean#L21-L27

import Mathlib
import Definitions.hex_a2.hex_98.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand_Places
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_98.hex_d6.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GroundTheory.GroupCoh
open scoped NumberField.LiesOver
open SemiLocal (PlacesOver)
noncomputable section
open GroundTheory.Global.IdeleGroup
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open SemiLocal

theorem GroundTheory.Global.IdeleGroup.nonempty_placesOver_of_finite (v : HeightOneSpectrum (𝓞 K)) :
    Nonempty (PlacesOver L v) := by sorry
