-- Prove2me | Theorems.hex_e4.hex_59.Thm_Formalism_FourierDecayAlt_P_PBC_GermData_phiG_bdd
-- name    : Formalism.FourierDecayAlt.P.PBC.GermData.phiG_bdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:54:06.102253+00:00
-- url     : https://prove2.me/theorems/e459e152-0f4a-592b-9b8f-2de0112d5de7
-- title:
--   Germ Data: phi G bdd
-- statement:
--   The Germ Data construction uses the phi G bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCSplit.lean#L82-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCSplit.lean#L82-L95

import Definitions.hex_a5.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLim
import Definitions.hex_39.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
variable {Y : Finset H} {U P Q : Fin f → H × ℂ → H × ℂ → ℂ} {hat : Fin f → ℂ → H → H → ℂ}

theorem Formalism.FourierDecayAlt.P.PBC.GermData.phiG_bdd (hG : GermData Y U P Q hat) (κ : H → H → ℂ) :
    ∃ C : ℝ, ∀ x x' : crystallineComparison.V f, ‖phiG Y κ U x x'‖ ≤ C ∧ ‖phiG Y κ P x x'‖ ≤ C ∧ ‖phiG Y κ Q x x'‖ ≤ C := by sorry
