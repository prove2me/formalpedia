-- Prove2me | Theorems.hex_e5.hex_06.Thm_Formalism_MainNotions_ColumnSystems_Pf_cl_hockey_low
-- name    : Formalism.MainNotions.ColumnSystems.Pf.cl_hockey_low
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:03:44.43695+00:00
-- url     : https://prove2.me/theorems/e506f791-9052-5962-8e9d-89429177f519
-- title:
--   Pf: cl hockey low
-- statement:
--   The Pf construction uses the cl hockey low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean#L125-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean#L125-L194

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.cl_hockey_low (m B : ℕ) (La : ℝ) (hm : 4 ≤ m) (hB : m + 1 ≤ B) (hLa0 : 0 ≤ La) (hLa : 4 * La ≤ (m : ℝ) + 1) :
    (1 - Real.exp (-La / 3)) * (sd m B : ℝ) ≤
      ((∑ jp ∈ range (⌊La * (B : ℝ) / ((m : ℝ) + 1)⌋₊ + 1), sdXi m (B - jp) : ℕ) : ℝ) := by sorry
