-- Prove2me | Theorems.hex_e1.hex_46.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_co
-- name    : Formalism.FourierDecayAlt.P.PBI.Sm.cd_co
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:13:46.235987+00:00
-- url     : https://prove2.me/theorems/e146bfa5-b5ef-53dc-86f1-06c114ce6753
-- title:
--   Sm: cd co
-- statement:
--   The Sm construction uses the cd co property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L208-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L208-L210

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r : ℕ}

theorem Formalism.FourierDecayAlt.P.PBI.Sm.cd_co {c : E → Co r} (h1 : ∀ a, ContDiffAt ℝ ∞' (fun y => (c y).1 a) x)
    (h2 : ∀ a, ContDiffAt ℝ ∞' (fun y => (c y).2.1 a) x) (h3 : ContDiffAt ℝ ∞' (fun y => (c y).2.2.1) x)
    (h4 : ContDiffAt ℝ ∞' (fun y => (c y).2.2.2) x) : ContDiffAt ℝ ∞' c x := by sorry
