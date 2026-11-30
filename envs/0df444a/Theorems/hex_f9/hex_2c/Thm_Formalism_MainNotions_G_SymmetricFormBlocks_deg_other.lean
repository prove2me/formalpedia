-- Prove2me | Theorems.hex_f9.hex_2c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_deg_other
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.deg_other
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:48:10.601718+00:00
-- url     : https://prove2.me/theorems/f92ce7b2-cac5-5770-ab86-a14cf8462fe7
-- title:
--   Symmetric Form Blocks: deg other
-- statement:
--   The Symmetric Form Blocks construction uses the deg other property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LettersExt.lean#L53-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LettersExt.lean#L53-L80

import Definitions.hex_ce.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BoxOfFibres
import Definitions.hex_e4.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LettersExt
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
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.deg_other (aTop aTop' : Fin X.s → ℕ) (b : SegBlock X.s X.r) (x : Lv C0 CE1 CE2 X)
    (hag : ∀ l : Fin X.s, (l : ℕ) < (X.S C0 CE1 CE2).sigma → aTop l = aTop' l)
    (q : Fin (2 * X.s + 1)) (hq : ¬ ∃ i : Fin (X.S C0 CE1 CE2).t, 2 * ((X.S C0 CE1 CE2).sigma + (i : ℕ)) + 1 = (q : ℕ)) :
    (lLL C0 CE1 CE2 X aTop b x).deg q = (lLL C0 CE1 CE2 X aTop' b x).deg q := by sorry
