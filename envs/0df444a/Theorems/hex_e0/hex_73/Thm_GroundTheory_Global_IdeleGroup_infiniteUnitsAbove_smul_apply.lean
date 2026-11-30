-- Prove2me | Theorems.hex_e0.hex_73.Thm_GroundTheory_Global_IdeleGroup_infiniteUnitsAbove_smul_apply
-- name    : GroundTheory.Global.IdeleGroup.infiniteUnitsAbove_smul_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:02:46.633926+00:00
-- url     : https://prove2.me/theorems/e0735d27-7c02-5f01-a066-56d3d9153ce3
-- title:
--   Idele Group: infinite Units Above smul apply
-- statement:
--   The Idele Group construction uses the infinite Units Above smul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/InfinitePlaces.lean#L194-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/InfinitePlaces.lean#L194-L200

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : InfinitePlace K)

theorem GroundTheory.Global.IdeleGroup.infiniteUnitsAbove_smul_apply (σ : L ≃ₐ[K] L)
    (y : (w : v.placesOver L) → (w.1.Completion)ˣ) (w : v.placesOver L) :
    (((σ • y) w : (w.1.Completion)ˣ) : w.1.Completion) =
      infiniteCompletionMap (σ : L ≃+* L) w.1
        (y ⟨w.1.comap ((σ : L ≃+* L) : L →+* L), comap_mem_placesOver v σ w⟩) := by sorry
