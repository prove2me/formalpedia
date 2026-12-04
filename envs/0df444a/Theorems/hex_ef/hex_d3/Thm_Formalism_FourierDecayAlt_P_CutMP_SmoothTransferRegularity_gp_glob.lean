-- Prove2me | Theorems.hex_ef.hex_d3.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_glob
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gp_glob
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:38:02.484515+00:00
-- url     : https://prove2.me/theorems/efd376d3-9d84-53f6-b961-4c0fb8dfbb5d
-- title:
--   Smooth Transfer Regularity: gp glob
-- statement:
--   The Smooth Transfer Regularity construction uses the gp glob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GroupEquationsPostHolds.lean#L255-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GroupEquationsPostHolds.lean#L255-L278

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_9c.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupEquationsPostHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gp_glob {n : ℕ} {J : B.Mat k r → E} {U : Set (B.Mat k r)} {F : B.Mat k r → E} {g : B.Mat k r}
    (hU : IsOpen U) (hgU : g ∈ U) (hF : ContDiffOn ℝ (n : WithTop ℕ∞) F U)
    (hJF : ∀ x ∈ U, x ∈ Q.Glev k r 0 → J x = F x) :
    ∃ (V : Set (B.Mat k r)) (J' : B.Mat k r → E), IsOpen V ∧ g ∈ V ∧ ContDiff ℝ (n : WithTop ℕ∞) J' ∧
      ∀ x ∈ V, x ∈ Q.Glev k r 0 → J x = J' x := by sorry
