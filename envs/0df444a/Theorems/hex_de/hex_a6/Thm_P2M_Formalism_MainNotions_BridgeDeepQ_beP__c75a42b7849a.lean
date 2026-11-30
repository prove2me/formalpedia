-- Prove2me | Theorems.hex_de.hex_a6.Thm_P2M_Formalism_MainNotions_BridgeDeepQ_beP__c75a42b7849a
-- name    : P2M_Formalism_MainNotions_BridgeDeepQ_beP__c75a42b7849a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:54.733781+00:00
-- url     : https://prove2.me/theorems/dea678cf-d481-5b02-8554-a9cfda068708
-- title:
--   P2 M Formalism Main Notions Bridge Deep Q be P  c75a42b7849a: P2 M Formalism Main Notions Bridge Deep Q be P  c75a42b7849a
-- statement:
--   The P2 M Formalism Main Notions Bridge Deep Q be P  c75a42b7849a construction uses the P2 M Formalism Main Notions Bridge Deep Q be P  c75a42b7849a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeDeepQ.lean#L36-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeDeepQ.lean#L36-L54

import Definitions.hex_f3.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfKnown
import Mathlib
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_b0.hex_1b.Def_Formalism_FlagUnipotentLattices_HeightThresholdInequalities
import Definitions.hex_75.hex_b8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeDeepQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeDeepQ
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates
open Formalism.HermitianLatticeCounting.S7 (P0 b1 beP)

theorem P2M_Formalism_MainNotions_BridgeDeepQ_beP__c75a42b7849a {n : ℕ} {b : ℝ} (hn : 1 ≤ n) (hc : 2 * Real.sqrt (n : ℝ) ≤ b ^ 2) (P : ℕ) :
    beP n P b ≤ 3 * (n : ℝ) * (b ^ 2 + (P : ℝ) * n) := by sorry

alias «Formalism».«MainNotions».«BridgeDeepQ».«beP₂» := P2M_Formalism_MainNotions_BridgeDeepQ_beP__c75a42b7849a
