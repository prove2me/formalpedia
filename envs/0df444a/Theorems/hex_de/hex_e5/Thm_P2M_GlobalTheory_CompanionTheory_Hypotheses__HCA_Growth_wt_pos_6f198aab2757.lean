-- Prove2me | Theorems.hex_de.hex_e5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_pos_6f198aab2757
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_pos_6f198aab2757
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:02:57.640102+00:00
-- url     : https://prove2.me/theorems/dee5c721-9e3e-5739-a92f-edcf0f8548f3
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt pos 6f198aab2757: P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt pos 6f198aab2757
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt pos 6f198aab2757 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt pos 6f198aab2757 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L169-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L169-L182

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
import Theorems.hex_0f.hex_c3.Thm_Formalism_L2_DIV_CSD_wt_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
open MeasureTheory GroundTheory.Heights₂.Theta.SecondKind
variable {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_pos_6f198aab2757 {ε : Fin n → Bool} (hn : 0 < n) (g : UJ ε) : 0 < wt (uMat g) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Growth».«wt_pos» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_pos_6f198aab2757
