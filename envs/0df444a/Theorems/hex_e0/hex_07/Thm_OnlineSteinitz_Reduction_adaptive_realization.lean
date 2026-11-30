-- Prove2me | Theorems.hex_e0.hex_07.Thm_OnlineSteinitz_Reduction_adaptive_realization
-- name    : OnlineSteinitz.Reduction.adaptive_realization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:36.550818+00:00
-- url     : https://prove2.me/theorems/e007d958-472a-439d-b7f2-a4298c8c646a
-- title:
--   An adaptive adversary's run equals the run on its realized input
-- statement:
--   Let an adaptive adversary choose the vector at time $t$ as a function of $t$ and the placement records produced so far, and run Algorithm 1 for $T$ steps against it. Then there is a fixed sequence $v_0,\dots,v_{T-1}$, each $v_t$ being one of the adversary's possible answers at time $t$, such that the adaptive run coincides with the run of Algorithm 1 on the fixed input $v_0,\dots,v_{T-1}$.
--
--   This is the step in Theorem 2.1 by which a pathwise guarantee, valid for every realized input, transfers to adaptive adversaries.
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, Theorem 2.1 (p.6) and its proof (p.10): deterministic guarantee against adaptive inputs

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem adaptive_realization {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (ω : Node T → Ω) (adversary : ℕ → List (ℕ × E) → E) :
    ∃ v : Fin T → E, (∀ i : Fin T, ∃ h : List (ℕ × E), v i = adversary i.val h) ∧
      adaptiveExecute rules ω adversary = execute rules ω (List.ofFn v) := by sorry

end OnlineSteinitz.Reduction
