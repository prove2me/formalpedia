-- Prove2me | Theorems.hex_e3.hex_d4.Thm_Formalism_MainNotions_flipTwoThree_b_log_spread
-- name    : Formalism.MainNotions.flipTwoThree.b_log_spread
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:04:27.833134+00:00
-- url     : https://prove2.me/theorems/e3d4c558-931c-55cd-bd86-728ec5ab4e1b
-- title:
--   flip Two Three: b log spread
-- statement:
--   The flip Two Three construction uses the b log spread property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L286-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L286-L341

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset

theorem Formalism.MainNotions.flipTwoThree.b_log_spread {D : D7} {u : D.what₂.Word} {T g1 g2 : ℕ} {Cn x b L b' Sc eta : ℝ}
    (h : Nums D T g1 g2 Cn x b L b' Sc eta) (hw : Wts D u Cn x b b' Sc eta) (τ : D.what₂.Tau) :
    Real.log (((D.fm u).lam D.R.m τ).spread : ℝ) ≤ (Real.log (Cn + 4) + 1) * L := by sorry
