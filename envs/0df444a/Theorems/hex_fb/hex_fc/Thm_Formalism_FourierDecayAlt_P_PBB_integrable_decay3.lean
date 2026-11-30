-- Prove2me | Theorems.hex_fb.hex_fc.Thm_Formalism_FourierDecayAlt_P_PBB_integrable_decay3
-- name    : Formalism.FourierDecayAlt.P.PBB.integrable_decay3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:50:37.712124+00:00
-- url     : https://prove2.me/theorems/fbfc3766-a970-545f-8e47-05c31453e4e1
-- title:
--   PBB: integrable decay3
-- statement:
--   The PBB construction uses the integrable decay3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TendstoLevelNormOfRegularization.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TendstoLevelNormOfRegularization.lean#L13-L19

import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_e1.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoLevelNormOfRegularization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.PBB.integrable_decay3 : Integrable (fun c : ℂ => ((1 + ‖c‖) ^ 3)⁻¹) := by sorry
