-- Prove2me | Theorems.hex_f0.hex_92.Thm_Formalism_DworkPowerSeriesWeights_OddLevelGainBounds_cap_le_odd_shift_bound
-- name    : Formalism.DworkPowerSeriesWeights.OddLevelGainBounds.cap_le_odd_shift_bound
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:52:34.04332+00:00
-- url     : https://prove2.me/theorems/f092e811-e310-4efd-8da5-0859dfba5ae0
-- title:
--   Odd Level Gain Bounds: cap le odd shift bound
-- statement:
--   The Odd Level Gain Bounds construction uses the cap le odd shift bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/OneLetterGaussJets/OneLetterGaussProofs/CapLeOddShiftBound.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/OneLetterGaussJets/OneLetterGaussProofs/CapLeOddShiftBound.lean#L18-L35

import Definitions.hex_33.hex_f5.Def_Formalism_GaussJetBounds_OneLetterGaussJets_StatementA
import Definitions.hex_76.hex_15.Def_Formalism_GaussJetBounds_GaussJetProofs_CapacityLeReachCapacity
import Definitions.hex_5e.hex_64.Def_Formalism_GaussJetBounds_OneLetterGaussJets_OneLetterGaussProofs_CapLeOddShiftBound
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
open Formalism Formalism.DworkPowerSeriesWeights Formalism.DworkPowerSeriesWeights.OddLevelGainBounds
open Formalism.IncomingBounds

theorem Formalism.DworkPowerSeriesWeights.OddLevelGainBounds.cap_le_odd_shift_bound (l d : ℕ) [NeZero d] (TT : Finset (ZMod d)) (nu1 nu2 size : ZMod d → ℕ)
    (s : ZMod d) (j : ℤ) (hj : j < 0) (hodd : Odd j)
    (hsz : l ^ (-j).toNat ≤ Dl d TT nu1 size (s + (j : ZMod d))) :
    capL d TT nu1 nu2 (s + (j : ZMod d)) ≤ WcapOneLetter l d TT nu1 nu2 size s := by sorry
