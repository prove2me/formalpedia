-- Prove2me | Theorems.hex_f9.hex_1a.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_smul_ite_one
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.smul_ite_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:52:36.421903+00:00
-- url     : https://prove2.me/theorems/f91a98a7-9101-5292-9e36-ca97f4181f04
-- title:
--   Symmetric Form Blocks: smul ite one
-- statement:
--   The Symmetric Form Blocks construction uses the smul ite one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ProdProdIte.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ProdProdIte.lean#L20-L21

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.smul_ite_one (n : ℕ) (c : Prop) [Decidable c] : n • (if c then 1 else 0 : ℕ) = if c then n else 0 := by sorry
