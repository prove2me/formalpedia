-- Prove2me | Theorems.hex_f2.hex_cd.Thm_Formalism_DworkPowerSeriesWeights_capacity_le_reachCapacity
-- name    : Formalism.DworkPowerSeriesWeights.capacity_le_reachCapacity
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:56:03.008013+00:00
-- url     : https://prove2.me/theorems/f2cd220a-49b3-4d93-8e84-e2e4728e4d05
-- title:
--   Dwork Power Series Weights: capacity le reach Capacity
-- statement:
--   The Dwork Power Series Weights construction uses the capacity le reach Capacity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/CapacityLeReachCapacity.lean#L219-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/CapacityLeReachCapacity.lean#L219-L239

import Definitions.hex_e3.hex_27.Def_Formalism_GaussJetBounds_GenLogInverse
import Definitions.hex_e1.hex_c8.Def_Formalism_GaussJetBounds_StatementA
import Definitions.hex_85.hex_8a.Def_Formalism_IncomingBounds_FlowDegreeBounds_PadicValFactorialRatioProd
import Definitions.hex_76.hex_15.Def_Formalism_GaussJetBounds_GaussJetProofs_CapacityLeReachCapacity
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
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds

theorem Formalism.DworkPowerSeriesWeights.capacity_le_reachCapacity (l d : ℕ) [NeZero d] (TT : Finset (ZMod d)) (nu1 nu2 size : ZMod d → ℕ)
    (s : ZMod d) (j : ℤ) (hj : j < 0) (hodd : Odd j)
    (hsz : l ^ (-j).toNat ≤ size (s + (j : ZMod d))) :
    capL d TT nu1 nu2 (s + (j : ZMod d)) ≤ Wcap l d TT nu1 nu2 size s := by sorry
