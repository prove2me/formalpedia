-- Prove2me | Theorems.hex_e1.hex_5d.Thm_Formalism_FourierDecayAlt_P_CutMP_CapInv_qm_right
-- name    : Formalism.FourierDecayAlt.P.CutMP.CapInv.qm_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:47:00.014016+00:00
-- url     : https://prove2.me/theorems/e15d352f-96c4-5813-afd9-e6564ff38379
-- title:
--   Cap Inv: qm right
-- statement:
--   The Cap Inv construction uses the qm right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAInv.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAInv.lean#L87-L98

import Definitions.hex_2b.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAGrp
import Definitions.hex_0c.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapAdInv
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_25.hex_0b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AAInvTrans
import Definitions.hex_40.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.CapInv
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JFxB Formalism.FourierDecayAlt.P.JFxE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.CapInv.qm_right {y : Mat k r} (hy : y ∈ GV k r) (f : Mat k r → E) {t : ℕ} (hf : CkOn ((t : ℕ) : ℕ∞) (GV k r) f)
    (a b : Fin t → Fin (2 * r + k + 1)) (u : ℂ) : ∀ g ∈ GV k r,
      qminorOp (Q.EH k r) a b u (fun x => f (x * y)) g = qminorOp (EHc k r y) a b u f (g * y) := by sorry
