-- Prove2me | Theorems.hex_fb.hex_71.Thm_Formalism_FourierDecayAlt_P_Qx6_lvlA
-- name    : Formalism.FourierDecayAlt.P.Qx6.lvlA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:14.714436+00:00
-- url     : https://prove2.me/theorems/fb71b52f-a16f-571e-b367-c1507d8f6989
-- title:
--   Qx6: lvl A
-- statement:
--   The Qx6 construction uses the lvl A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMStepA.lean#L352-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMStepA.lean#L352-L443

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_09.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMStepA
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
open Matrix Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ}

theorem Formalism.FourierDecayAlt.P.Qx6.lvlA (hz : inWb k r z) (hz' : inWb k r z') (l : Fin r) (hl : l.val + 1 = r) {D' : Set (Mx k r)}
    (hD : IsDom k r z z' l.castSucc D') {J₀ : Mx k r → E} (hs : SmoothLev k r l.castSucc D' J₀)
    (hL : LeftEq k r z l.castSucc D' J₀) (hR : RightEq k r z' l.castSucc D' J₀) (Y : ℂ) {c : Fin r → ℂ}
    (hc : c ∈ OmX r) {g : Mx k r} (hg : g ∈ Glev k r l.succ) (hgD : g ∈ Dc1 l D' c) :
    Formalism.FourierDecayAlt.P.CutMP.NLv k r z z' l.castSucc (uC k r l.succ Y - 1) J₀ (w1 k r l (c l) * g) =
      -((uC k r l.succ Y - 1 - ((mdim k r l.succ - 1 : ℕ) : ℂ)) •
          tL k r z z' l.succ Y 0 1 (fun x => J₀ (w1 k r l (c l) * x)) g -
        pbOp l (fun c' => tL k r z z' l.succ Y 0 1 (fun x => J₀ (w1 k r l (c' l) * x)) g) c) -
      (star (c l))⁻¹ • tL k r z z' l.succ Y 1 1 (fun x => J₀ (w1 k r l (c l) * x)) g := by sorry
