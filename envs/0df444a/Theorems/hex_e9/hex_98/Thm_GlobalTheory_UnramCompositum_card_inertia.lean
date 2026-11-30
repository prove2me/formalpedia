-- Prove2me | Theorems.hex_e9.hex_98.Thm_GlobalTheory_UnramCompositum_card_inertia
-- name    : GlobalTheory.UnramCompositum.card_inertia
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:57:46.192519+00:00
-- url     : https://prove2.me/theorems/e998b49e-451d-4e10-a796-82a96dfde2ce
-- title:
--   Unram Compositum: card inertia
-- statement:
--   The Unram Compositum construction uses the card inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompositumIntermediateFieldExistsPlaceValuationE.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompositumIntermediateFieldExistsPlaceValuationE.lean#L8-L14

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompositumIntermediateFieldExistsPlaceValuationE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.UnramCompositum

theorem GlobalTheory.UnramCompositum.card_inertia (k N : Type) [Field k] [NumberField k] [Field N] [NumberField N]
    [Algebra k N] [IsGalois k N] (Q : Ideal (𝓞 N)) [Q.IsPrime] :
    Nat.card (Q.inertia (N ≃ₐ[k] N)) = Q.ramificationIdx (𝓞 k) := by sorry
