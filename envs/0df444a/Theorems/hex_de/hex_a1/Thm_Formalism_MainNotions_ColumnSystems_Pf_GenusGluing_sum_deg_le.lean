-- Prove2me | Theorems.hex_de.hex_a1.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_sum_deg_le
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.sum_deg_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T04:51:26.382933+00:00
-- url     : https://prove2.me/theorems/dea1f4c4-6b98-560b-b880-82bc978b19cb
-- title:
--   Genus Gluing: sum deg le
-- statement:
--   The Genus Gluing construction uses the sum deg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXPH.lean#L100-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXPH.lean#L100-L126

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_5f.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXPH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.ColumnSystems.Pf.Col

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.sum_deg_le {s r : ℕ} (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ) (b : SegBlock s r)
    (lv : Fin (blockData p S aTop aPlus m b).T.t → ℕ) (jp : ℕ) (l : Fin s) (hl : (l : ℕ) < S.sigma) :
    (∑ a : Fin (2 * s + 1), if a.val < 2 * l.val + 1 ∧
        ((blockData p S aTop aPlus m b).lettersAt lv jp).vec a = true then
        (((blockData p S aTop aPlus m b).lettersAt lv jp).deg a : ℤ) else 0) ≤
      ∑ l' : Fin s, (if (l' : ℕ) ≤ (l : ℕ) then (b.w l' : ℤ) else 0) := by sorry
