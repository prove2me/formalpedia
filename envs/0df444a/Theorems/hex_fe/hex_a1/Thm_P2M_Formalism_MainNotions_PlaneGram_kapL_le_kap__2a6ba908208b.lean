-- Prove2me | Theorems.hex_fe.hex_a1.Thm_P2M_Formalism_MainNotions_PlaneGram_kapL_le_kap__2a6ba908208b
-- name    : P2M_Formalism_MainNotions_PlaneGram_kapL_le_kap__2a6ba908208b
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:00:00.558872+00:00
-- url     : https://prove2.me/theorems/fea1d42d-1537-447a-a3c8-26ef7f792d54
-- title:
--   P2 M Formalism Main Notions Plane Gram kap L le kap  2a6ba908208b: P2 M Formalism Main Notions Plane Gram kap L le kap  2a6ba908208b
-- statement:
--   The P2 M Formalism Main Notions Plane Gram kap L le kap  2a6ba908208b construction uses the P2 M Formalism Main Notions Plane Gram kap L le kap  2a6ba908208b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/CgeZeroIffIntegral.lean#L418-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/CgeZeroIffIntegral.lean#L418-L419

import Definitions.hex_15.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_MemPolKIff
import Definitions.hex_8d.hex_2e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_CgeZeroIffIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {K : Type} [Field K] (v : AddValuation K (WithTop ℚ))

theorem P2M_Formalism_MainNotions_PlaneGram_kapL_le_kap__2a6ba908208b {p : ℕ} (hp : 2 ≤ p) {r : ℕ} (hr : 1 ≤ r) {L : Type} [Fintype L] (d : L → ℕ) :
    kapL p r d ≤ kap p r d := by sorry

alias «Formalism».«MainNotions».«PlaneGram».«kapL_le_kap'» := P2M_Formalism_MainNotions_PlaneGram_kapL_le_kap__2a6ba908208b
