-- Prove2me | Theorems.hex_f0.hex_41.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_local_bound_eleven_comparison
-- name    : Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.local_bound_eleven_comparison
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:18:16.852989+00:00
-- url     : https://prove2.me/theorems/f041329a-58a7-581d-a0e8-727de3f4ceee
-- title:
--   Dwork Power Series Weights: local bound eleven comparison
-- statement:
--   The Dwork Power Series Weights construction uses the local bound eleven comparison property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LocalBoundElevenComparison.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LocalBoundElevenComparison.lean#L33-L54

import Definitions.hex_13.hex_b7.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_UniformBoundAllData
import Definitions.hex_4c.hex_91.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LogbAddOneNonneg
import Definitions.hex_de.hex_b1.Def_Formalism_GaussJetBounds_OneLetterGaussJets_GainDominatesOddLevelSum
import Definitions.hex_9e.hex_0b.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LocalBoundElevenComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel

theorem Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.local_bound_eleven_comparison (L : product_zeroth_first_parts.Loc) (k : ℕ) (w E : ZMod L.d → ℝ) (hk : 3 ≤ k) (hw : ∀ s, 0 < w s)
    (hE : ∀ s, 0 ≤ E s ∧ E s ≤ 4 * w s)
    (hD1 : ∀ s, s ∉ L.TT → (L.Dl s : ℝ) = ((k : ℝ) - 1) * w s + E s)
    (hD2 : ∀ s, s ∈ L.TT → (L.Dl s : ℝ) = ((k : ℝ) - 1) * w s - 2 * w s + E s) :
    Formalism.BasicNotions.lpF L.l L.d (fun s => ((k : ℝ) - 1) * w s) - 11 * (∑ s, w s) / (L.l : ℝ) ≤ L.FD := by sorry
