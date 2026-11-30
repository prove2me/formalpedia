-- Prove2me | Theorems.hex_f3.hex_52.Thm_O3_stage9Actual_certificate_audit_n1
-- name    : O3.stage9Actual_certificate_audit_n1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:48:15.111342+00:00
-- url     : https://prove2.me/theorems/f352871b-4a80-4d88-b5e8-eceeee64fb52
-- title:
--   O3: stage9 Actual certificate audit n1
-- statement:
--   Exact actual-execution audit at horizon `n=1`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9FiniteDataOGMG.lean#L152-L159
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9FiniteDataOGMG.lean#L152-L159

import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.stage9Actual_certificate_audit_n1
    (oracle : PairOracle d) (M : ℝ) (U : Vec d) (fstar : ℝ) (hM : M ≠ 0) :
    let cfg := stage9ExecutionConfig 1 oracle M U
    ogmgFunctionValue cfg 0 - fstar -
        (stage9Theta 1 0) ^ 2 / (2 * M) * ogmgGradientSq cfg 1 =
      Stage9Certificate.ogmgCertificateRhs 1 (stage9Kappa 1)
        (stage9ActualPsi cfg fstar) (ogmgPairTerm cfg) := by sorry
