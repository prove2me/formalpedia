-- Prove2me | Theorems.hex_fe.hex_df.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_ofFn
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gp_ofFn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:39:45.089976+00:00
-- url     : https://prove2.me/theorems/fedf52af-16aa-501f-8782-f2903af92852
-- title:
--   Smooth Transfer Regularity: gp of Fn
-- statement:
--   The Smooth Transfer Regularity construction uses the gp of Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GroupEquationsPostHolds.lean#L108-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GroupEquationsPostHolds.lean#L108-L119

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_9c.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupEquationsPostHolds
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gp_ofFn {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {m t : ℕ}
    (Eop : Fin m → Fin m → (B.Mat k r → E') → B.Mat k r → E') (a b : Fin t → Fin m) (u : ℂ)
    (σ : Equiv.Perm (Fin t)) :
    (List.ofFn fun j : Fin t => fun y : B.Mat k r → E' =>
      (if a (σ j) = b j then (u - ((j : ℕ) : ℂ)) • y else 0) + Eop (a (σ j)) (b j) y) =
    (List.ofFn fun j : Fin t => ((if a (σ j) = b j then u - ((j : ℕ) : ℂ) else 0), a (σ j), b j)).map
      (gpLtr Eop) := by sorry
