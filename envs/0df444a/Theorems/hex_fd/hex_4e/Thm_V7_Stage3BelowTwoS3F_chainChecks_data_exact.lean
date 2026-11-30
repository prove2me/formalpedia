-- Prove2me | Theorems.hex_fd.hex_4e.Thm_V7_Stage3BelowTwoS3F_chainChecks_data_exact
-- name    : V7.Stage3BelowTwoS3F.chainChecks_data_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:58:25.934957+00:00
-- url     : https://prove2.me/theorems/fd4e72d2-1aad-4e74-9691-373ff916aba3
-- title:
--   Stage3 Below Two S3 F: chain Checks data exact
-- statement:
--   The Stage3 Below Two S3 F construction uses the chain Checks data exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean#L96-L123
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean#L96-L123

import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.chainChecks_data_exact (cached : CachedPair d) (oracle : PairOracle d)
    (trace : List (Observation d))
    (hcached : cached.observation = oracle.observe cached.observation.point)
    (htrace : TraceExact oracle trace) :
    GuardDataExact cached oracle
      ⟨trace, chainChecks cached.observation trace, .radius cached.observation⟩ := by sorry
