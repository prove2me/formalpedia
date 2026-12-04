-- Prove2me | Theorems.hex_f8.hex_fe.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_ldV_rtransl
-- name    : Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.ldV_rtransl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:25:50.613131+00:00
-- url     : https://prove2.me/theorems/f8fe9cce-594a-5495-8231-05ade8fe9510
-- title:
--   Partial Bessel Left Word Lemmas: ld V rtransl
-- statement:
--   The Partial Bessel Left Word Lemmas construction uses the ld V rtransl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L60-L63

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.ldV_rtransl (X t : Mat k r) (f : Mat k r → E) (g : Mat k r) :
    LdV X (fun y => f (y * t)) g = LdV X f (g * t) := by sorry
