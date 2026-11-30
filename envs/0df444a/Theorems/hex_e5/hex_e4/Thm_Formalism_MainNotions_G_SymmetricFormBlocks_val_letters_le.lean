-- Prove2me | Theorems.hex_e5.hex_e4.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_val_letters_le
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.val_letters_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:26:51.685882+00:00
-- url     : https://prove2.me/theorems/e5e4f4c6-9b8e-593d-bb70-9f4654a1a7b3
-- title:
--   Symmetric Form Blocks: val letters le
-- statement:
--   The Symmetric Form Blocks construction uses the val letters le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ValFactSumLe.lean#L62-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ValFactSumLe.lean#L62-L92

import Definitions.hex_3c.hex_64.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfNumericBound
import Definitions.hex_b6.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ValFactSumLe
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.val_letters_le (μ : M.BVar N r G.T.t →₀ ℕ) (d : Fin (N + 1) → ℕ)
    (hw : ∀ a, Finsupp.weight (wL (r := r) G a) μ = d a) (L : ℕ) (hL : ∀ a, Nat.log p (d a) ≤ L) :
    padicValNat p (∏ a, (d a)!) ≤ padicValNat p (μ.prod fun _ k => k !) + ((N + 1) * r + (G.T.t + 1) * 2) * L := by sorry
