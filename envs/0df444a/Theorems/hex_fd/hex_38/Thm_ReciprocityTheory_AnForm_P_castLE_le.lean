-- Prove2me | Theorems.hex_fd.hex_38.Thm_ReciprocityTheory_AnForm_P_castLE_le
-- name    : ReciprocityTheory.AnForm.P.castLE_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:57:48.458017+00:00
-- url     : https://prove2.me/theorems/fd38e813-2810-4af0-bd03-ec826c3bb89a
-- title:
--   P: cast LE le
-- statement:
--   The P construction uses the cast LE le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/HomDensB.lean#L168-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/HomDensB.lean#L168-L170

import Definitions.hex_2a.hex_f3.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDensA
import Definitions.hex_17.hex_04.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDensB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Polynomial Matrix
noncomputable section

theorem ReciprocityTheory.AnForm.P.castLE_le {N m : ℕ} (hm : m ≤ N) {i j : Fin m} (h : i ≤ j) :
    Fin.castLE hm i ≤ Fin.castLE hm j := by sorry
