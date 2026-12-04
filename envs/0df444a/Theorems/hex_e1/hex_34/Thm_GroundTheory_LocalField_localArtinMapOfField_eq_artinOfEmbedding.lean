-- Prove2me | Theorems.hex_e1.hex_34.Thm_GroundTheory_LocalField_localArtinMapOfField_eq_artinOfEmbedding
-- name    : GroundTheory.LocalField.localArtinMapOfField_eq_artinOfEmbedding
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:51:57.381352+00:00
-- url     : https://prove2.me/theorems/e13479ae-6d1f-5b1f-aa54-9c04ef7c282a
-- title:
--   Local Field: local Artin Map Of Field eq artin Of Embedding
-- statement:
--   The Local Field construction uses the local Artin Map Of Field eq artin Of Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinAbstractField.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinAbstractField.lean#L106-L111

import Mathlib
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_68.hex_53.Def_GroundTheory_LocalFields_LocalArtinAbstractField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]

theorem GroundTheory.LocalField.localArtinMapOfField_eq_artinOfEmbedding {Ω : Type*} [Field Ω] [Algebra K Ω]
    [IsSepClosure K Ω] (ι : L →ₐ[K] Ω) : localArtinMapOfField K L = artinOfEmbedding ι := by sorry
