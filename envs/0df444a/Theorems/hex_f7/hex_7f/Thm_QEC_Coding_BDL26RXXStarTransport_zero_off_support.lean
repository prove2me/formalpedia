-- Prove2me | Theorems.hex_f7.hex_7f.Thm_QEC_Coding_BDL26RXXStarTransport_zero_off_support
-- name    : QEC.Coding.BDL26RXXStarTransport.zero_off_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T06:23:41.484271+00:00
-- url     : https://prove2.me/theorems/f77f5401-d164-4896-9bfa-1b5743ef823c
-- title:
--   BDL26 RXXStar Transport: zero off support
-- statement:
--   The BDL26 RXXStar Transport construction uses the zero off support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport/Geometry.lean#L67-L71
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport/Geometry.lean#L67-L71

import Definitions.hex_cb.hex_ac.Def_QEC_Coding_FiniteAlternatingConstruction_RXQBlockTransport
import Definitions.hex_34.hex_5d.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport_Geometry
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXXStarTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXXStarTransport.zero_off_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : Word BDL26Field ι) (Y : Finset ι) (hw : hammingSupport w ⊆ Y)
    (p : ι) (hp : p ∉ Y) : w p=0 := by sorry
