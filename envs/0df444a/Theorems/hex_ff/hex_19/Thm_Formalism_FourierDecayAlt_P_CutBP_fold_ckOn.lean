-- Prove2me | Theorems.hex_ff.hex_19.Thm_Formalism_FourierDecayAlt_P_CutBP_fold_ckOn
-- name    : Formalism.FourierDecayAlt.P.CutBP.fold_ckOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:07:23.956713+00:00
-- url     : https://prove2.me/theorems/ff196dd3-370c-5c62-904c-3da1f38baf50
-- title:
--   Cut BP: fold ck On
-- statement:
--   The Cut BP construction uses the fold ck On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/cut_PtwCut.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/cut_PtwCut.lean#L37-L40

import Definitions.hex_73.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimEvT
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_04.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVLocal
import Definitions.hex_31.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCV
import Definitions.hex_67.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_PtwCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Matrix MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.fold_ckOn (s : ℂ) : ∀ (w : List C.Letter) (H : B.Mat k r → (Wq →L[ℂ] Wp)), B.CkOn ⊤ (B.GV k r) H →
    B.CkOn ⊤ (B.GV k r) (w.foldr (fun a G => s • Q.CV k r (a.2 : ℂ) G) H)
  := by sorry
