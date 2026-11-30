-- Prove2me | Theorems.hex_e5.hex_a9.Thm_Formalism_RepresentationBoundsCohomology_BR_key_mul
-- name    : Formalism.RepresentationBoundsCohomology.BR.key_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:49:23.908806+00:00
-- url     : https://prove2.me/theorems/e5a98e07-ed6c-4fdb-9993-2a7b7afd10d9
-- title:
--   BR: key mul
-- statement:
--   The BR construction uses the key mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/CoprimeLiftProofs/KeyMul.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/CoprimeLiftProofs/KeyMul.lean#L12-L18

import Definitions.hex_cd.hex_60.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_LengthMapQuotLe
import Definitions.hex_a2.hex_d8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CupKillAdm
import Definitions.hex_3a.hex_61.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_KeyMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG

theorem Formalism.RepresentationBoundsCohomology.BR.key_mul {O A T' G : Type*} [CommRing O] [Ring A] [Algebra O A] [CommRing T'] [Algebra T' A]
    [Group G] (r : G →* A) (χ : G →* T'ˣ) (g : G) (c : O) (b x : A) :
    (c • (((χ g : T'ˣ) : T') • (b * r g⁻¹))) * (uElt r χ g * x) = c • (b * x) := by sorry
