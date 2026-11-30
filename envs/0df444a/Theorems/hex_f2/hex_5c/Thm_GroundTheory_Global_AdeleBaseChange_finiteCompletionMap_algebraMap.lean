-- Prove2me | Theorems.hex_f2.hex_5c.Thm_GroundTheory_Global_AdeleBaseChange_finiteCompletionMap_algebraMap
-- name    : GroundTheory.Global.AdeleBaseChange.finiteCompletionMap_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:58:18.60614+00:00
-- url     : https://prove2.me/theorems/f25c0cc2-7bca-5eb6-bff5-6c3d68ff4667
-- title:
--   Adele Base Change: finite Completion Map algebra Map
-- statement:
--   The Adele Base Change construction uses the finite Completion Map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L67-L70

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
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
open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing NumberField.LiesOver
noncomputable section
open GroundTheory.Global.AdeleBaseChange
variable {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
variable {M M' : Type*} [Field M] [NumberField M] [Field M'] [NumberField M']

theorem GroundTheory.Global.AdeleBaseChange.finiteCompletionMap_algebraMap (τ : M ≃+* M') (w' : HeightOneSpectrum (𝓞 M')) (l : M) :
    finiteCompletionMap τ w' (algebraMap M _ l) = algebraMap M' (w'.adicCompletion M') (τ l) := by sorry
