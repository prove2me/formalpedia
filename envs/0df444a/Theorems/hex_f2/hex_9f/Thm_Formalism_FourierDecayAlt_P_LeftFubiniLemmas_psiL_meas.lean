-- Prove2me | Theorems.hex_f2.hex_9f.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_psiL_meas
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.psiL_meas
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:51:15.961623+00:00
-- url     : https://prove2.me/theorems/f29f1dad-c8d1-5c40-82e6-36677855b3d0
-- title:
--   Left Fubini Lemmas: psi L meas
-- statement:
--   The Left Fubini Lemmas construction uses the psi L meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightCosetActionMeasurePreserving.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightCosetActionMeasurePreserving.lean#L48-L53

import Definitions.hex_9b.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaXiSplit
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Definitions.hex_fc.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCosetActionMeasurePreserving
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.psiL_meas (p ρ : ℕ) : Measurable (psiL k p ρ) := by sorry
