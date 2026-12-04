-- Prove2me | Theorems.hex_f4.hex_58.Thm_Formalism_FourierDecayAlt_P_PBG_pairJ_formLev_congrGV
-- name    : Formalism.FourierDecayAlt.P.PBG.pairJ_formLev_congrGV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:36:47.318363+00:00
-- url     : https://prove2.me/theorems/f458600b-9302-5aa6-aa69-9b0553a39681
-- title:
--   PBG: pair J form Lev congr GV
-- statement:
--   The PBG construction uses the pair J form Lev congr GV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGCongr.lean#L248-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGCongr.lean#L248-L254

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBG.pairJ_formLev_congrGV (T : D.LevTower k r Wp Wq) (s : ℂ) (j : Fin (r + 1)) (w : List C.Letter)
    (ys : List ℝ) (x y : Wd.Ix (Fin (KB.plusW ys w).length) → B.Mat k (r - j) → (Wq →L[ℂ] Wp))
    (x' y' : Wd.Ix (Fin (KB.minusW ys w).length) → B.Mat k (r - j) → (Wq →L[ℂ] Wp))
    (hx : ∀ a, ∀ g ∈ B.GV k (r - j), x a g = y a g) (hx' : ∀ a, ∀ g ∈ B.GV k (r - j), x' a g = y' a g) :
    KB.pairJ (D.formLev T s j w) ys x x' = KB.pairJ (D.formLev T s j w) ys y y' := by sorry
