-- Prove2me | Theorems.hex_f5.hex_6c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_segChain_deg_even
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.segChain_deg_even
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:36:11.714153+00:00
-- url     : https://prove2.me/theorems/f56c0cc5-fa84-5781-bdc4-691875cb55de
-- title:
--   Symmetric Form Blocks: seg Chain deg even
-- statement:
--   The Symmetric Form Blocks construction uses the seg Chain deg even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/DigitsOKOfCompat.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/DigitsOKOfCompat.lean#L13-L19

import Definitions.hex_c0.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CoarseCLower
import Definitions.hex_63.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DigitsOKOfCompat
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {s : ℕ} {p r : ℕ} (S : SegData s) (aTop : Fin s → ℕ) (b : SegBlock s r)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.segChain_deg_even (x : Fin (2 * s + 1)) (u : Fin s) (hx : (x : ℕ) = 2 * (u : ℕ)) (hu : S.sigma ≤ (u : ℕ)) :
    (segChain p S aTop b).deg x = b.o u := by sorry
