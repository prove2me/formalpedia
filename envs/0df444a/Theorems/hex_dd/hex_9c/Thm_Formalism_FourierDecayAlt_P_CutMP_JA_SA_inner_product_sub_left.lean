-- Prove2me | Theorems.hex_dd.hex_9c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_inner_product_sub_left
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.inner_product_sub_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:53:58.29426+00:00
-- url     : https://prove2.me/theorems/dd9ca77e-5bb2-5901-85ec-7684519a901e
-- title:
--   SA: inner product sub left
-- statement:
--   The SA construction uses the inner product sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpFundQ.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpFundQ.lean#L106-L108

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_f0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpFundQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
open Formalism.FourierDecayAlt.P.MAx2.Adj
noncomputable section
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.inner_product_sub_left {f g V : SmQ r TT} (hV : V ∈ Test r TT) : ip0 (f - g) V = ip0 f V - ip0 g V := by sorry
