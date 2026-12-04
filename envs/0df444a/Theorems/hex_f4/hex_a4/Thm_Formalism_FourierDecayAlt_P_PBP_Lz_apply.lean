-- Prove2me | Theorems.hex_f4.hex_a4.Thm_Formalism_FourierDecayAlt_P_PBP_Lz_apply
-- name    : Formalism.FourierDecayAlt.P.PBP.Lz_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:34:47.382706+00:00
-- url     : https://prove2.me/theorems/f4a43083-28df-5583-aac2-5ca9ffae3eef
-- title:
--   PBP: Lz apply
-- statement:
--   The PBP construction uses the Lz apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasePointInChart.lean#L134-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasePointInChart.lean#L134-L141

import Definitions.hex_97.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadPictureEmptyWord
import Definitions.hex_f7.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointInChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.PBP.Lz_apply {n : ℕ} (h0 : 0 < n) (v : ℂ) : (Lz (n := n)) v = Pi.single ⟨0, h0⟩ v := by sorry
