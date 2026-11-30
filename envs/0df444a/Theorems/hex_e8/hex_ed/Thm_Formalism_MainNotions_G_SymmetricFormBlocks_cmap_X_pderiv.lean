-- Prove2me | Theorems.hex_e8.hex_ed.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_cmap_X_pderiv
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.cmap_X_pderiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:29:20.405671+00:00
-- url     : https://prove2.me/theorems/e8edfc2d-33c7-503d-8ccf-146733d7acca
-- title:
--   Symmetric Form Blocks: cmap X pderiv
-- statement:
--   The Symmetric Form Blocks construction uses the cmap X pderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CmapMemRestrictSupport.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CmapMemRestrictSupport.lean#L38-L50

import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
import Definitions.hex_85.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CmapMemRestrictSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G
variable {K L σ : Type} [CommRing K] [CommRing L] (f : K →+ L)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.cmap_X_pderiv (v w : σ) (y : MvPolynomial σ K) :
    cmap f (X v * pderiv w y) = X v * pderiv w (cmap f y) := by sorry
