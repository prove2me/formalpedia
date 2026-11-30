-- Prove2me | Theorems.hex_e8.hex_07.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_hom_chain
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.hom_chain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:58.523127+00:00
-- url     : https://prove2.me/theorems/e8073786-47d0-523c-87ba-d5fa35e45890
-- title:
--   Symmetric Form Blocks: hom chain
-- statement:
--   The Symmetric Form Blocks construction uses the hom chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SLetCastSucc.lean#L73-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SLetCastSucc.lean#L73-L90

import Definitions.hex_98.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfValuationBound
import Definitions.hex_71.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SLetCastSucc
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
open MvPolynomial Finset Formalism.GM Formalism.GM.M
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.hom_chain (a : Fin (N + 1)) (LL : M.Letters N) (y : MvPolynomial (Fin N × Fin r) ℚ_[p])
    (hy : y ∈ M.Pol p r LL) :
    IsWeightedHomogeneous (wL (r := r) G a) (rename (M.chainEmb N r G.T.t) y) (chDeg LL a) := by sorry
