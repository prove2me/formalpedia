-- Prove2me | Theorems.hex_e7.hex_ac.Thm_GroundTheory_Global_IdeleClassLimit_coe_norm_of_eq
-- name    : GroundTheory.Global.IdeleClassLimit.coe_norm_of_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:04:45.013897+00:00
-- url     : https://prove2.me/theorems/e7ac4924-2a30-5056-8dfd-e3a7d52b6c7b
-- title:
--   Idele Class Limit: coe norm of eq
-- statement:
--   The Idele Class Limit construction uses the coe norm of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/InvariantsGalois.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/InvariantsGalois.lean#L26-L32

import Mathlib
import Definitions.hex_21.hex_85.Def_GroundTheory_GlobalFields_IdeleClassGroup_Invariants
import Definitions.hex_54.hex_47.Def_GroundTheory_LocalFields_CompleteTrivial
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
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
open NumberField IntermediateField GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield

theorem GroundTheory.Global.IdeleClassLimit.coe_norm_of_eq {K L : Subgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)} [(L.subgroupOf K).FiniteIndex]
    {F E : FiniteSubfield} (h : F ≤ E) (hK : K = F.1.fixingSubgroup) (hL : L = E.1.fixingSubgroup)
    (c : IdeleClassGroup E.1) (hc : of E c ∈ fixedModule IdeleClassLimit L) :
    (norm IdeleClassLimit K L ⟨of E c, hc⟩ : IdeleClassLimit) =
      of F (FiniteSubfield.ideleClassNorm h c) := by sorry
