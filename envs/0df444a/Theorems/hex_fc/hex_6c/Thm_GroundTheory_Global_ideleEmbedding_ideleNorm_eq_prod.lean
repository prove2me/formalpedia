-- Prove2me | Theorems.hex_fc.hex_6c.Thm_GroundTheory_Global_ideleEmbedding_ideleNorm_eq_prod
-- name    : GroundTheory.Global.ideleEmbedding_ideleNorm_eq_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:45:04.77704+00:00
-- url     : https://prove2.me/theorems/fc6c1035-e3fa-5697-ba83-65913333bcac
-- title:
--   Global: idele Embedding idele Norm eq prod
-- statement:
--   The Global construction uses the idele Embedding idele Norm eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/ConjugateNorm.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/ConjugateNorm.lean#L83-L89

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_a8.hex_a9.Def_GroundTheory_GlobalFields_IdeleClassGroup_ConjugateNorm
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
open IsDedekindDomain NumberField AdeleBaseChange
open scoped NumberField.AdeleRing
noncomputable section
variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  {ι : Type*} [Fintype ι]

theorem GroundTheory.Global.ideleEmbedding_ideleNorm_eq_prod (τ : ι → (M ≃ₐ[K] M))
    (hτ : Function.Injective fun i ↦ (τ i : M →ₐ[K] M).comp (IsScalarTower.toAlgHom K L M))
    (hcard : Fintype.card ι = Module.finrank K L) (x : IdeleGroup L) :
    ideleEmbedding K M (ideleNorm K L x) = ∏ i, τ i • ideleEmbedding L M x := by sorry
