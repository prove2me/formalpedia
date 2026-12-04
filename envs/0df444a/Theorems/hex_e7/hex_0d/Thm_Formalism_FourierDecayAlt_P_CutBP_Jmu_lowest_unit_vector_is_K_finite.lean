-- Prove2me | Theorems.hex_e7.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_lowest_unit_vector_is_K_finite
-- name    : Formalism.FourierDecayAlt.P.CutBP.Jmu.lowest_unit_vector_is_K_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:19:49.971067+00:00
-- url     : https://prove2.me/theorems/e70d1309-9565-5c3a-a135-8edc8953251a
-- title:
--   Jmu: lowest unit vector is K finite
-- statement:
--   The Jmu construction uses the lowest unit vector is K finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJmuFacts.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJmuFacts.lean#L19-L20

import Definitions.hex_88.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmu
import Definitions.hex_5c.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPfKFin
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_16.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuFacts
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [CompleteSpace Wp] [CompleteSpace Wq]
variable {Bs : B.RealPlaceData k r Wp Wq} {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {h : ℝ}
  {u u' : Fin k → ℝ} {νq νq' : Measure (Formalism.QuantumDeterminants.Mt k r)} {A : JDat k r Wp Wq}

theorem Formalism.FourierDecayAlt.P.CutBP.Jmu.lowest_unit_vector_is_K_finite (hG : A.Good Bs ε lam h u u' νq νq') : PI.UpqRep.IsKFinHpk (k := k) (r := r) A.σ A.w0 := by sorry
