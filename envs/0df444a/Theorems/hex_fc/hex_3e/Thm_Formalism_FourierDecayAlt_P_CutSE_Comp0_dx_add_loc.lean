-- Prove2me | Theorems.hex_fc.hex_3e.Thm_Formalism_FourierDecayAlt_P_CutSE_Comp0_dx_add_loc
-- name    : Formalism.FourierDecayAlt.P.CutSE.Comp0.dx_add_loc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:14:18.841463+00:00
-- url     : https://prove2.me/theorems/fc3ec3bc-36f5-594b-9fb1-5f77d2af3bc9
-- title:
--   Comp0: dx add loc
-- statement:
--   The Comp0 construction uses the dx add loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralCompositionZero.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralCompositionZero.lean#L23-L27

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_3c.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulGPf
import Definitions.hex_ff.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellVanishingOfCommute
import Definitions.hex_d3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralCompositionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutSE.Comp0
variable {k r : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E']

theorem Formalism.FourierDecayAlt.P.CutSE.Comp0.dx_add_loc {UU : Set (B.Mat k r)} {x : Bool × B.Mat k r} (hx : B.inLie k r x.2) {f₁ f₂ : B.Mat k r → E}
    (h₁ : B.CkOn 1 UU f₁) (h₂ : B.CkOn 1 UU f₂) {g : B.Mat k r} (hgU : g ∈ UU) (hg : g ∈ B.GV k r) :
    BetaSesquilinearity.Dx x (fun g => f₁ g + f₂ g) g = BetaSesquilinearity.Dx x f₁ g + BetaSesquilinearity.Dx x f₂ g := by sorry
