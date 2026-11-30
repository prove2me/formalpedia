-- Prove2me | Theorems.hex_dd.hex_2e.Thm_V7_Stage3BelowTwoS3F_cocoPairHolds_iff_not_fails
-- name    : V7.Stage3BelowTwoS3F.cocoPairHolds_iff_not_fails
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:12:52.000049+00:00
-- url     : https://prove2.me/theorems/dd2e7630-21fd-4cc0-a12c-7ff3cb2f2a47
-- title:
--   Stage3 Below Two S3 F: coco Pair Holds iff not fails
-- statement:
--   The Stage3 Below Two S3 F construction uses the coco Pair Holds iff not fails property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean#L144-L149
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean#L144-L149

import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.cocoPairHolds_iff_not_fails (p M : ℝ) (oracle : PairOracle d)
    (x y : Point d) :
    cocoPairHolds p M (oracle.observe x) (oracle.observe y) ↔
      ¬ GuardFails p M oracle (cocoCheck (oracle.observe x) (oracle.observe y)).failure := by sorry
