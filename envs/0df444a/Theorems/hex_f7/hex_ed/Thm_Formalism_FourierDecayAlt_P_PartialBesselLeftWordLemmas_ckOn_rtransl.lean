-- Prove2me | Theorems.hex_f7.hex_ed.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_ckOn_rtransl
-- name    : Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.ckOn_rtransl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:32:02.611239+00:00
-- url     : https://prove2.me/theorems/f7ede48f-d103-56f4-be33-d506b3cf5b7b
-- title:
--   Partial Bessel Left Word Lemmas: ck On rtransl
-- statement:
--   The Partial Bessel Left Word Lemmas construction uses the ck On rtransl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L133-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L133-L138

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

theorem Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.ckOn_rtransl {m : ℕ∞} {f : Mat k r → E} (hf : CkOn m (GV k r) f) {t : Mat k r} (ht : t ∈ GV k r) :
    CkOn m (GV k r) (fun y => f (y * t)) := by sorry
