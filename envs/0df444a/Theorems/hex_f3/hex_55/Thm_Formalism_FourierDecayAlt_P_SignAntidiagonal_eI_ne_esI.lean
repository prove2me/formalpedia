-- Prove2me | Theorems.hex_f3.hex_55.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_eI_ne_esI
-- name    : Formalism.FourierDecayAlt.P.SignAntidiagonal.eI_ne_esI
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:03:48.60785+00:00
-- url     : https://prove2.me/theorems/f355d237-a9a2-508c-b252-b4988965f91e
-- title:
--   Sign Antidiagonal: e I ne es I
-- statement:
--   The Sign Antidiagonal construction uses the e I ne es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPerturbedVectorOrthogonal.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPerturbedVectorOrthogonal.lean#L18-L19

import Definitions.hex_35.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInsertionVectorOrthogonal
import Definitions.hex_33.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianPerturbedVectorOrthogonal
import Theorems.hex_61.hex_b2.Thm_PI_IsotropicReflections_eI_ne_esI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.QuantumDeterminants
noncomputable section
variable {k : ℕ} (m : ℕ) (i : Fin (m + 1)) (ν : Fin (2 * (m + 1) + k + 1) → ℂ)

theorem Formalism.FourierDecayAlt.P.SignAntidiagonal.eI_ne_esI (a b : Fin (m + 1)) : eI k (m + 1) a ≠ esI k (m + 1) b := by sorry
