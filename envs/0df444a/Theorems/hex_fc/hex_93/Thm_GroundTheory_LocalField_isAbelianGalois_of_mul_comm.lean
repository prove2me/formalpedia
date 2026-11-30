-- Prove2me | Theorems.hex_fc.hex_93.Thm_GroundTheory_LocalField_isAbelianGalois_of_mul_comm
-- name    : GroundTheory.LocalField.isAbelianGalois_of_mul_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:04:09.156859+00:00
-- url     : https://prove2.me/theorems/fc934730-a316-5891-9911-25ecf83bc004
-- title:
--   Local Field: is Abelian Galois of mul comm
-- statement:
--   The Local Field construction uses the is Abelian Galois of mul comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/KroneckerWeber.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/KroneckerWeber.lean#L23-L25

import Mathlib
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_10.hex_ae.Def_GroundTheory_LocalFields_LubinTateLimit
import Definitions.hex_b9.hex_4f.Def_GroundTheory_LocalFields_PrincipalUnitsRank
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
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
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

theorem GroundTheory.LocalField.isAbelianGalois_of_mul_comm (L : IntermediateField K Ω) [IsGalois K L]
    (h : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) : IsAbelianGalois K L := by sorry
