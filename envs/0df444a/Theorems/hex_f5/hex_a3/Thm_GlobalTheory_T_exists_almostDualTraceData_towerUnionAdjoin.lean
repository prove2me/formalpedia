-- Prove2me | Theorems.hex_f5.hex_a3.Thm_GlobalTheory_T_exists_almostDualTraceData_towerUnionAdjoin
-- name    : GlobalTheory.T.exists_almostDualTraceData_towerUnionAdjoin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:08:21.220144+00:00
-- url     : https://prove2.me/theorems/f5a39c55-84e7-4657-9ec5-5a7c81f5476d
-- title:
--   T: exists almost Dual Trace Data tower Union Adjoin
-- statement:
--   The T construction uses the exists almost Dual Trace Data tower Union Adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAlmostDualTraceDataTowerUnionAdjoinStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAlmostDualTraceDataTowerUnionAdjoinStatement.lean#L8-L9

import Mathlib
import Definitions.hex_95.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataTowerUnionAdjoin
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_af.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataTowerUnionAdjoinStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_almostDualTraceData_towerUnionAdjoin : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], p ≠ 2 → IsClo p Ω → ∀ (T : Tower p Ω) (F : Finset (integralClosure (O0 p) Ω)), ∃ (C : Subalgebra (O0 p) (integralClosure (O0 p) Ω)) (tr : (integralClosure (O0 p) Ω) → (integralClosure (O0 p) Ω)) (n : ℕ) (a b : Fin n → (integralClosure (O0 p) Ω)), (↑F : Set (integralClosure (O0 p) Ω)) ⊆ C ∧ IsTrData (towerAlg T) C tr a b (p : (integralClosure (O0 p) Ω)) := by sorry
