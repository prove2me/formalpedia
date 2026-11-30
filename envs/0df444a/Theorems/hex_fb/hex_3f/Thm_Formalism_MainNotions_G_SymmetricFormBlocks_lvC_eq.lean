-- Prove2me | Theorems.hex_fb.hex_3f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_lvC_eq
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.lvC_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:48:29.970147+00:00
-- url     : https://prove2.me/theorems/fb3f70f5-b4b9-56a0-95a5-f5dc52dd9367
-- title:
--   Symmetric Form Blocks: lv C eq
-- statement:
--   The Symmetric Form Blocks construction uses the lv C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ProdProdIte.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ProdProdIte.lean#L66-L71

import Definitions.hex_b6.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ValFactSumLe
import Definitions.hex_df.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ProdProdIte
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
open Finset Formalism.GM Formalism.GM.M
open scoped Nat
variable (p : ℕ) [hp : Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.lvC_eq (j : Fin G.T.t → ℕ) (jp : ℕ) :
    lvC (r := r) G j jp * degFact G j jp = (∏ a, fL G j jp a) * ((∏ i, binT (r := r) G j jp i) * binP (r := r) G jp) := by sorry
