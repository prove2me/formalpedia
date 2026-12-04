-- Prove2me | Theorems.hex_ff.hex_77.Thm_Formalism_FourierDecayAlt_P_CutSE_sl_hasFDerivAt
-- name    : Formalism.FourierDecayAlt.P.CutSE.sl_hasFDerivAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:08:18.721704+00:00
-- url     : https://prove2.me/theorems/ff7797ef-3735-52c4-8fc5-ab5acf18ffd0
-- title:
--   Cut SE: sl has FDeriv At
-- statement:
--   The Cut SE construction uses the sl has FDeriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSliceAsm.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSliceAsm.lean#L43-L51

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
import Definitions.hex_66.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutSE.sl_hasFDerivAt (X : ActualOps k r z z' π π') (l : Fin r) (Ξ : RadSp k r z z' π π') (y : Fin r → ℂ)
    (g : Mx k r) {s : ℂ} (hs : s ≠ 0) :
    HasFDerivAt (fun s' => hsVecR ((Ξ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s') g))
      (Complex.reCLM.smulRight (hsVecR ((Dx X l Ξ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) g)) +
        Complex.imCLM.smulRight (hsVecR ((Dy X l Ξ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) g))) s := by sorry
