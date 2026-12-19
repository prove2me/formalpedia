-- Prove2me | Theorems.hex_e4.hex_83.Thm_Formalism_FourierDecayAlt_P_CutBP_fibre_stepCpt
-- name    : Formalism.FourierDecayAlt.P.CutBP.fibre_stepCpt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T23:44:09.544923+00:00
-- url     : https://prove2.me/theorems/e4838721-997e-585e-bc2d-ace31a7458e3
-- title:
--   Cut BP: fibre step Cpt
-- statement:
--   The Cut BP construction uses the fibre step Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L1406-L1481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L1406-L1481

import Lean
import Definitions.hex_ed.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptManual
import Definitions.hex_c4.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptCopy
import Definitions.hex_af.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMainCpt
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

theorem Formalism.FourierDecayAlt.P.CutBP.fibre_stepCpt :
  ∀ {P : Formalism.FourierDecayAlt.M.Par} {Wp Wq : Type} [inst : NormedAddCommGroup.{0} Wp]
    [inst_1 : InnerProductSpace.{0, 0} Complex Wp] [inst_2 : NormedAddCommGroup.{0} Wq]
    [inst_3 : InnerProductSpace.{0, 0} Complex Wq] [inst_4 : FiniteDimensional.{0, 0} Complex Wp]
    [inst_5 : FiniteDimensional.{0, 0} Complex Wq],
    Formalism.FourierDecayAlt.P5.ThmPActualCpt →
      ∀ (p : Formalism.FourierDecayAlt.KB.Pl P Wp Wq)
        (X :
          Formalism.FourierDecayAlt.B.Mat (Formalism.FourierDecayAlt.M.Par.k P) (Formalism.FourierDecayAlt.M.Par.r P) →
            ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} Complex) Wq Wp)
        (Y : Finset.{0} Real) (w : List.{0} Formalism.FourierDecayAlt.C.Letter) (Cb : Real),
        Formalism.FourierDecayAlt.KB.InDDplus2 P (Formalism.FourierDecayAlt.KB.Pl.l0 p)
            (Formalism.FourierDecayAlt.D.LevTower.base (Formalism.FourierDecayAlt.KB.Pl.T p)) Cb
            (Formalism.FourierDecayAlt.KB.Pl.Θ p) →
          Formalism.FourierDecayAlt.KB.CptCoef
              (Formalism.FourierDecayAlt.D.LevTower.base (Formalism.FourierDecayAlt.KB.Pl.T p)) X →
            Formalism.FourierDecayAlt.TBB.AdmW P (Formalism.FourierDecayAlt.KB.Pl.l0 p) Y w →
              ∀ (j : Nat),
                LE.le.{0} j (Formalism.FourierDecayAlt.M.Par.r P) →
                  ∀ (c : Fin j → Complex),
                    (∀ (l : Fin j), Ne.{1} (c l) 0) →
                      And
                        (MeasureTheory.Integrable.{0, 0}
                          (fun (t : Complex) =>
                            Formalism.FourierDecayAlt.P.CutBP.EE p X w (HAdd.hAdd.{0, 0, 0} j 1) (Fin.snoc.{1} c t))
                          MeasureTheory.MeasureSpace.volume.{0})
                        (Eq.{1} (Formalism.FourierDecayAlt.P.CutBP.EE p X w j c)
                          (MeasureTheory.integral.{0, 0} MeasureTheory.MeasureSpace.volume.{0} fun (t : Complex) =>
                            Formalism.FourierDecayAlt.P.CutBP.EE p X w (HAdd.hAdd.{0, 0, 0} j 1) (Fin.snoc.{1} c t))) := by sorry
