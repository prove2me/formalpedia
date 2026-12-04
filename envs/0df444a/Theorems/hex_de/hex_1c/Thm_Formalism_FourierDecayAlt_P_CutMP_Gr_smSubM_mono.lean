-- Prove2me | Theorems.hex_de.hex_1c.Thm_Formalism_FourierDecayAlt_P_CutMP_Gr_smSubM_mono
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gr.smSubM_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:18:49.420389+00:00
-- url     : https://prove2.me/theorems/de1c8bc0-cdeb-5bb7-bf17-d6e0d8b746b7
-- title:
--   Gr: sm Sub M mono
-- statement:
--   The Gr construction uses the sm Sub M mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGraded.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGraded.lean#L31-L34

import Definitions.hex_32.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFFName
import Definitions.hex_b8.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory NumberField
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gr
noncomputable section
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.CutMP.Gr.smSubM_mono {m m' : ℕ∞} (h : m ≤ m') : smSubM r TT m' ≤ smSubM r TT m := by sorry
