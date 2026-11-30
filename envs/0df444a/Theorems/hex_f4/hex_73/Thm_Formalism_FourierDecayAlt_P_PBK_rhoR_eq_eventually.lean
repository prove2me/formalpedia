-- Prove2me | Theorems.hex_f4.hex_73.Thm_Formalism_FourierDecayAlt_P_PBK_rhoR_eq_eventually
-- name    : Formalism.FourierDecayAlt.P.PBK.rhoR_eq_eventually
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T02:53:43.397882+00:00
-- url     : https://prove2.me/theorems/f4732285-f3d7-4f1f-83c9-85edaedd8e3d
-- title:
--   PBK: rho R eq eventually
-- statement:
--   The PBK construction uses the rho R eq eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormOfMemRootSetOne.lean#L149-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormOfMemRootSetOne.lean#L149-L177

import Definitions.hex_7c.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RootPushforwardDensity
import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_df.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormOfMemRootSetOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBK
open MeasureTheory Filter Topology Set Polynomial
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.PBK.rhoR_eq_eventually (s : ℕ) (σ : ℂ) :
    ∀ᶠ x in cocompact ℂ, rhoR s σ x = (1 - σ / (x + σ)) ^ (((s - 1 : ℕ) : ℂ) * (s : ℂ)⁻¹) := by sorry
