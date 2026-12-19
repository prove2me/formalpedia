-- Prove2me | Theorems.hex_fc.hex_49.Thm_Formalism_FourierDecayAlt_P_CutBP_germCutPD_of_partsCpt
-- name    : Formalism.FourierDecayAlt.P.CutBP.germCutPD_of_partsCpt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T23:44:07.071623+00:00
-- url     : https://prove2.me/theorems/fc496e4a-05ef-544c-ad43-511b1519593d
-- title:
--   Cut BP: germ Cut PD of parts Cpt
-- statement:
--   The Cut BP construction uses the germ Cut PD of parts Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L1215-L1283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L1215-L1283

import Lean
import Definitions.hex_ed.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptManual
import Definitions.hex_c4.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptCopy
import Definitions.hex_af.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMainCpt
import Theorems.hex_a8.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lt
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lt
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_54.hex_61.Thm_P2M_UpperTheory_Reformulated_B_OneParameterGroupDifferentiableAtZero_main__3d69916e5d32
import Theorems.hex_64.hex_82.Thm_P2M_UpperTheory_Reformulated_B_Qi39_det_norm_le__ef491038fe38

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 0

theorem Formalism.FourierDecayAlt.P.CutBP.germCutPD_of_partsCpt :
  Formalism.FourierDecayAlt.P5.ThmPActualCpt →
    ∀ {Wp Wq : Type} [inst : NormedAddCommGroup.{0} Wp] [inst_1 : InnerProductSpace.{0, 0} Complex Wp]
      [inst_2 : NormedAddCommGroup.{0} Wq] [inst_3 : InnerProductSpace.{0, 0} Complex Wq]
      [inst_4 : FiniteDimensional.{0, 0} Complex Wp] [inst_5 : FiniteDimensional.{0, 0} Complex Wq]
      {P : Formalism.FourierDecayAlt.M.Par} (p : Formalism.FourierDecayAlt.KB.Pl P Wp Wq) (nn χ : Real → Real)
      (F :
        Formalism.FourierDecayAlt.B.Mat (Formalism.FourierDecayAlt.M.Par.k P) (Formalism.FourierDecayAlt.M.Par.r P) →
          ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} Complex) Wq Wp)
      (Y : Finset.{0} Real) (K N : Nat) (Cb : Real),
      Formalism.FourierDecayAlt.KB.InDDplus2 P (Formalism.FourierDecayAlt.KB.Pl.l0 p)
          (Formalism.FourierDecayAlt.D.LevTower.base (Formalism.FourierDecayAlt.KB.Pl.T p)) Cb
          (Formalism.FourierDecayAlt.KB.Pl.Θ p) →
        Formalism.FourierDecayAlt.KB.CptCoef
            (Formalism.FourierDecayAlt.D.LevTower.base (Formalism.FourierDecayAlt.KB.Pl.T p)) F →
          Formalism.FourierDecayAlt.C6.IsCut0 χ →
            (∀ (y : Real), LT.lt.{0} 0 (nn y)) →
              Formalism.FourierDecayAlt.P.CutBP.GermContAll →
                Formalism.FourierDecayAlt.P.CutBP.GermDataLowAllCpt →
                  Formalism.FourierDecayAlt.P.CutBP.GermDataTopAllCpt →
                    Formalism.FourierDecayAlt.P.CutBP.PropGMean →
                      Formalism.FourierDecayAlt.P.CutBP.GermCutPD p nn χ F Y K N := by sorry
