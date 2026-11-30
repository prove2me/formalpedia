-- Prove2me | Theorems.hex_fc.hex_4b.Thm_O3_anchorPrefixMethod_runAnchor_of_anchor_run
-- name    : O3.anchorPrefixMethod_runAnchor_of_anchor_run
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:53:24.071842+00:00
-- url     : https://prove2.me/theorems/fc4ba9a1-a99f-4904-930a-7b0c85cd5f71
-- title:
--   O3: anchor Prefix Method run Anchor of anchor run
-- statement:
--   Converse reconstruction: every accepted causal run of the corresponding
--   fuel has one proof-level `runAnchor` result with identical accepted data and
--   trace.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L307-L339
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L307-L339

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
set_option autoImplicit true
open O3

theorem O3.anchorPrefixMethod_runAnchor_of_anchor_run (oracle : PairOracle d)
    (input : MethodInput d)
    (hlarge : input.eps < lpNorm (conjugateExponent input.p)
      (oracle.gradient input.x0))
    (anchorFuel : ℕ) (result : RunResult d)
    (hrun : (anchorPrefixMethod d).run oracle input (anchorFuel + 2) =
      some result) :
    ∃ ar : AnchorResult d,
      runAnchor oracle
        (anchorPrefixConfig input (oracle.value input.x0)
          (oracle.gradient input.x0)
          (lpNorm (conjugateExponent input.p) (oracle.gradient input.x0)))
        anchorFuel 0 [] = some ar ∧
      result.returned = ar.acceptedPoint ∧
      result.queries = [oracle.observe input.x0] ++ ar.observations := by sorry
