-- Prove2me | Theorems.hex_e0.hex_5d.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_lLL_ovr
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.lLL_ovr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:21:26.247581+00:00
-- url     : https://prove2.me/theorems/e05dba51-a2bf-5551-a907-1730b6957aca
-- title:
--   Symmetric Form Blocks: l LL ovr
-- statement:
--   The Symmetric Form Blocks construction uses the l LL ovr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LettersExt.lean#L82-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LettersExt.lean#L82-L111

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.lLL_ovr (a : Fin X.s → ℕ) (n : Fin (X.S C0 CE1 CE2).t → ℕ) (b : SegBlock X.s X.r) (x : Lv C0 CE1 CE2 X) :
    lLL C0 CE1 CE2 X (ovr (uTop (X.S C0 CE1 CE2)) a n) b x =
      (lLL C0 CE1 CE2 X a b x).setTies (gT C0 CE1 CE2 X b)
        (fun i : Fin (X.S C0 CE1 CE2).t =>
          (n i - ∑ c, b.ry (uTop (X.S C0 CE1 CE2) i) c) / (X.S C0 CE1 CE2).P X.p (uTop (X.S C0 CE1 CE2) i) - x.1 i) := by sorry
