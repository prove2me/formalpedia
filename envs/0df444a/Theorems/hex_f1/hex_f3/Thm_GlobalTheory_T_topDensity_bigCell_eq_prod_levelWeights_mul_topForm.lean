-- Prove2me | Theorems.hex_f1.hex_f3.Thm_GlobalTheory_T_topDensity_bigCell_eq_prod_levelWeights_mul_topForm
-- name    : GlobalTheory.T.topDensity_bigCell_eq_prod_levelWeights_mul_topForm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:05:32.843151+00:00
-- url     : https://prove2.me/theorems/f1f3599d-5182-510e-92e9-0146a32f4f35
-- title:
--   T: top Density big Cell eq prod level Weights mul top Form
-- statement:
--   The T construction uses the top Density big Cell eq prod level Weights mul top Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TopDensityBigCellEqProdLevelWeightsMulTopFormStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TopDensityBigCellEqProdLevelWeightsMulTopFormStatement.lean#L6-L7

import Mathlib
import Definitions.hex_3c.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityBigCellEqProdLevelWeightsMulTopForm
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_30.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityBigCellEqProdLevelWeightsMulTopFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.topDensity_bigCell_eq_prod_levelWeights_mul_topForm : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq) (H : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List C.Letter) (c : Fin (P.r + 1) → ℂ), (∀ a, c a ≠ 0) → TBB.Ew p (fun _ => 1) H (P.r + 1) w (TBB.bigPt P.r c) = (∏ i : Fin (P.r + 1), KB.levW P ((i : ℕ) + 1) (c i)) * (p.RR H (P.r + 1) w (TBB.bigPt P.r c) (TBB.bigPt P.r c)).re ∧ (p.RR H (P.r + 1) w (TBB.bigPt P.r c) (TBB.bigPt P.r c)).im = 0 ∧ 0 ≤ (p.RR H (P.r + 1) w (TBB.bigPt P.r c) (TBB.bigPt P.r c)).re := by sorry
