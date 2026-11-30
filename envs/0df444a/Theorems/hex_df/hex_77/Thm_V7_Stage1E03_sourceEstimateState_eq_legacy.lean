-- Prove2me | Theorems.hex_df.hex_77.Thm_V7_Stage1E03_sourceEstimateState_eq_legacy
-- name    : V7.Stage1E03.sourceEstimateState_eq_legacy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:34:54.552036+00:00
-- url     : https://prove2.me/theorems/df7733fe-1cc8-4a01-adc5-e5f2e0caf9ac
-- title:
--   Stage1 E03: source Estimate State eq legacy
-- statement:
--   The Stage1 E03 construction uses the source Estimate State eq legacy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Semantics.lean#L102-L112
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Semantics.lean#L102-L112

import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.semanticsPropDecidable

theorem V7.Stage1E03.sourceEstimateState_eq_legacy
    (inst : PositiveInstance 2 d x0) (eps M : ℝ) (heps : 0 < eps)
    (hG : eps < lpNorm 2 (inst.oracle.gradient x0)) (k : ℕ) :
    sourceEstimateState inst.oracle M x0 k =
      O3.euclideanEstimateState (legacyInstance inst eps heps hG) M k := by sorry
