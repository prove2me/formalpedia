-- Prove2me | Theorems.hex_f1.hex_92.Thm_Formalism_FourierDecayAlt_P_CutSE_omX_update_iff
-- name    : Formalism.FourierDecayAlt.P.CutSE.omX_update_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:28:09.156254+00:00
-- url     : https://prove2.me/theorems/f192e17b-9124-5d5e-aebd-f363bbbd204d
-- title:
--   Cut SE: om X update iff
-- statement:
--   The Cut SE construction uses the om X update iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEPairAtDeriv.lean#L56-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEPairAtDeriv.lean#L56-L71

import Definitions.hex_df.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeib
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD

theorem Formalism.FourierDecayAlt.P.CutSE.omX_update_iff {r : ℕ} (y : Fin r → ℂ) (l : Fin r) {s s' : ℂ} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    Function.update y l s ∈ OmX r ↔ Function.update y l s' ∈ OmX r := by sorry
