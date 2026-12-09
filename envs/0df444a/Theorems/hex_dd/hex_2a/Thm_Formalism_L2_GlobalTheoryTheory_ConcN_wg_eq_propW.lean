-- Prove2me | Theorems.hex_dd.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_wg_eq_propW
-- name    : Formalism.L2.GlobalTheoryTheory.ConcN.wg_eq_propW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:20:22.965322+00:00
-- url     : https://prove2.me/theorems/dd2a1f23-0211-5708-8ece-f55104afceef
-- title:
--   Conc N: wg eq prop W
-- statement:
--   The Conc N construction uses the wg eq prop W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L93-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L93-L100

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol

theorem Formalism.L2.GlobalTheoryTheory.ConcN.wg_eq_propW (f m N g q₁ d : ℕ) :
    Wg f m N g q₁ d = (f : ℝ) / (g : ℝ) + (2 * (f : ℝ) / (g : ℝ) +
      23 * (f : ℝ) * Real.log (g : ℝ) / Real.sqrt (g : ℝ) +
      2 * (f : ℝ) * (m : ℝ) * (1 / (4 * ((min q₁ d : ℕ) : ℝ)) + (1 + Real.log (N : ℝ)) / ((g : ℝ) - 1)) +
      (N : ℝ) / 2 * (7 / 8 : ℝ) ^ f +
      Real.exp (-(f : ℝ) / (5 * Real.log (N : ℝ)))) := by sorry
