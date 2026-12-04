-- Prove2me | Theorems.hex_f3.hex_2e.Thm_Formalism_FourierDecayAlt_P_CutMP_CapInv_post_AAvop
-- name    : Formalism.FourierDecayAlt.P.CutMP.CapInv.post_AAvop
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:48:18.690342+00:00
-- url     : https://prove2.me/theorems/f32ea7d6-e4dc-5ee5-9a3a-b815620a3520
-- title:
--   Cap Inv: post AAvop
-- statement:
--   The Cap Inv construction uses the post AAvop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAInv.lean#L300-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAInv.lean#L300-L307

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

theorem Formalism.FourierDecayAlt.P.CutMP.CapInv.post_AAvop (L : E →L[ℂ] E) (F : Mat k r → E) (hF : CkOn ((r : ℕ) : ℕ∞) (GV k r) F) (ell : ℂ)
    {g : Mat k r} (hg : g ∈ GV k r) :
    C3.AAvop k r r le_rfl ell (fun x => L (F x)) g = L (C3.AAvop k r r le_rfl ell F g) := by sorry
