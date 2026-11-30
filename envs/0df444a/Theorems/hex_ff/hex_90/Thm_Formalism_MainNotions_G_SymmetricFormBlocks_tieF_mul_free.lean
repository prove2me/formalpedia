-- Prove2me | Theorems.hex_ff.hex_90.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_tieF_mul_free
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.tieF_mul_free
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:59:33.816609+00:00
-- url     : https://prove2.me/theorems/ff903490-becb-4809-8559-5efc289cee94
-- title:
--   Symmetric Form Blocks: tie F mul free
-- statement:
--   The Symmetric Form Blocks construction uses the tie F mul free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PhisBRenameMul.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PhisBRenameMul.lean#L18-L27

import Definitions.hex_8c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestPlusAOf
import Definitions.hex_c9.hex_c7.Def_Formalism_PolynomialDimension_MultinomialDepth_TieOps
import Definitions.hex_38.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBRenameMul
import Theorems.hex_0a.hex_75.Thm_Formalism_InvariantFactorPaths_KP_LL_tieF_mul_free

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
open MvPolynomial
variable {k σ : Type} [Field k] {r : ℕ}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.tieF_mul_free (w e : Fin r → σ) (F m : MvPolynomial σ k) (hw : ∀ c, pderiv (w c) m = 0)
    (he : ∀ c, pderiv (e c) m = 0) : Formalism.GM.tieF w e (F * m) = Formalism.GM.tieF w e F * m := by sorry
