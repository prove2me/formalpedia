-- Prove2me | Theorems.hex_fa.hex_4d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kcomm
-- name    : Formalism.FourierDecayAlt.P.NFx4.NO.kcomm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:47:28.288937+00:00
-- url     : https://prove2.me/theorems/fa4d1cf7-416a-5069-904a-8e4f1839bd16
-- title:
--   NO: kcomm
-- statement:
--   The NO construction uses the kcomm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1343-L1371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1343-L1371

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.NFx4.NO.kcomm [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (hMZ : NF.MulZExists) (hAZ : NF.ActualZetaSmooth)
    {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ} {π : Q.Mx P.k P.r → (Wp →L[ℂ] Wp)}
    {π' : Q.Mx P.k P.r → (Wq →L[ℂ] Wq)}
    (hPl : Q.IsPlace P z z' π π') (X : Q.ActualOps P.k P.r z z' π π')
    (d : Q.NFData P (Q.Pr (Q.RadSp P.k P.r z z' π π')))
    (hL : Q.IsActualLevel X d.L) (hQQ : ∀ Y, X.QQ Y = d.QQ Y)
    (g : ℂ → ℂ) (hg : ContDiffOn ℝ ∞ g {ζ | P.TT < Complex.normSq ζ})
    (V : Module.End ℂ (Q.RadSp P.k P.r z z' π π')) (hV : NF.IsMulZ V g) (h : M.Ty P → ℂ) :
    Commute (d.κ h).1 V := by sorry
