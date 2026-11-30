-- Prove2me | Theorems.hex_f1.hex_e9.Thm_O3_anchorPrefixMethod_runFuel_anchoring_succ
-- name    : O3.anchorPrefixMethod_runFuel_anchoring_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:04.213078+00:00
-- url     : https://prove2.me/theorems/f1e91406-7892-5686-ad83-a4a3e43185e9
-- title:
--   O3: anchor Prefix Method run Fuel anchoring succ
-- statement:
--   One executable anchoring query, exposed without unfolding the subsequent
--   recursive machine step.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L126-L140
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L126-L140

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
set_option autoImplicit true
open O3

theorem O3.anchorPrefixMethod_runFuel_anchoring_succ (oracle : PairOracle d)
    (input : MethodInput d) (f0 : ℝ) (g0 : Vec d) (G : ℝ)
    (fuel epoch : ℕ) (history : OracleTrace d) :
    let cfg := anchorPrefixConfig input f0 g0 G
    let D := anchorRadius cfg.G cfg.M₀ epoch
    let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ epoch
    (anchorPrefixMethod d).runFuel oracle (fuel + 1)
        (.anchoring input f0 g0 G epoch) history =
      (anchorPrefixMethod d).runFuel oracle fuel
        (if oracle.value y ≤ cfg.f₀ - cfg.G * D / 2 then
          .accepted input f0 g0 G epoch
        else
          .anchoring input f0 g0 G (epoch + 1))
        (history ++ [oracle.observe y]) := by sorry
