-- Prove2me | Theorems.hex_f3.hex_b6.Thm_Formalism_FourierDecayAlt_P_CutBP_vecV_congr_gt
-- name    : Formalism.FourierDecayAlt.P.CutBP.vecV_congr_gt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:20:46.499523+00:00
-- url     : https://prove2.me/theorems/f3b66e14-715d-50a6-87fa-65240eb6b812
-- title:
--   Cut BP: vec V congr gt
-- statement:
--   The Cut BP construction uses the vec V congr gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopPtw.lean#L19-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopPtw.lean#L19-L40

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_7e.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCap
import Definitions.hex_ed.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopPtw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.vecV_congr_gt (Bs : B.RealPlaceData k r Wp Wq) (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (q : C.LPt)
    {H₁ H₂ : B.Mat k r → (Wq →L[ℂ] Wp)} (δ : ℝ)
    (h : ∀ g ∈ B.GV k r, δ < Gf k r Bs.z Bs.z' g → H₁ g = H₂ g)
    (hq : ¬ (0 < D.ptG (Tz k r Bs.z * Tz k r Bs.z') r q) ∨ δ < D.ptG (Tz k r Bs.z * Tz k r Bs.z') r q) :
    D.vecV Bs ν' m₀ H₁ q = D.vecV Bs ν' m₀ H₂ q := by sorry
