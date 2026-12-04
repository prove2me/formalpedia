-- Prove2me | Theorems.hex_fe.hex_96.Thm_Formalism_FourierDecayAlt_P_TLC_xf_rad
-- name    : Formalism.FourierDecayAlt.P.TLC.xf_rad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:04:44.193449+00:00
-- url     : https://prove2.me/theorems/fe96467f-3a67-590a-acf1-353f8af15d6b
-- title:
--   TLC: xf rad
-- statement:
--   The TLC construction uses the xf rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/XFibreOfParts.lean#L55-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/XFibreOfParts.lean#L55-L92

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_db.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Sq2UnitOfEqOneOfSq2EqDiv
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_d5.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XFibreOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.TL
open Formalism.FourierDecayAlt.P.TLC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.TLC.xf_rad (hCell : CellVals) (hOm : OmFacts) (hCapF : CapVFrame) {Wp Wq : Type} [NormedAddCommGroup Wp]
    [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    (Bs : B.RealPlaceData k r Wp Wq) (X : ActualOps k r Bs.z Bs.z' Bs.π Bs.π')
    {B0 : Fin k → Fin (2 * r + k + 1) → ℂ} (hB0 : IsFrameOf k r [Bs.z'] B0) (Y : ℂ)
    (Φ : RadSp k r Bs.z Bs.z' Bs.π Bs.π') (x : (Fin r → ℂ) × Mx k r) (hx : x ∈ DomR k r Bs.z Bs.z') :
    (X.t Y 1 1 Φ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2 = ((GGl k r Bs.z Bs.z' x.2 : ℝ) : ℂ) •
      xFib Bs B0 (Y + ((k : ℂ) - 2) / 2) (wCell k r (Fin.last r) x.1 * x.2) ((Φ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2) := by sorry
