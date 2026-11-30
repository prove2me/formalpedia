-- Prove2me | Theorems.hex_ee.hex_b8.Thm_OnlineRealSampling_Exact_Aux_online_pointwise
-- name    : OnlineRealSampling.Exact.Aux.online_pointwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:36.475914+00:00
-- url     : https://prove2.me/theorems/eeb8d657-b8e8-4ea7-90b9-3151f2b2afe3
-- title:
--   Deterministic invariants of Algorithm 2
-- statement:
--   Let all oracles produced by the adaptive rule be valid. Whenever the first $n$ iterations of Algorithm 2 (parameter $\epsilon$) halt, the persistent state $(t,\Delta,Z,M)$ satisfies $t=t_n$ and $\Delta=\Delta_n$ (the deterministic schedule of lines 3–5), $Z<M$, $M\le\Delta_{n+1}$ and, for $n\ge1$, $M\le\Delta_n$; there are exactly $n$ iteration records and the last one ends in the current persistent state.
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Algorithm 2 and (10), p. 8; Proposition 5.4

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- Deterministic facts about the persistent state after `n` iterations of Algorithm 2. -/
theorem online_pointwise (w : ℕ) (ε : ℝ) (orc : List ℕ → CDFOracle) (hv : ∀ h, (orc h).Valid)
    (ω : ℕ → Bool) (n : ℕ) (st : OnlineState)
    (h : onlineRun w ε (fun h => (orc h).toOracleAccess) ω n = some st) :
    st.ps.t = tSched ε n ∧ st.ps.Δ = deltaSched ε n ∧ st.ps.Z < st.ps.M ∧
      st.ps.M ≤ deltaSched ε (n + 1) ∧ (1 ≤ n → st.ps.M ≤ deltaSched ε n) ∧
      st.recs.length = n ∧ (∀ r ∈ st.recs.getLast?, r.after = st.ps) := by sorry
end OnlineRealSampling.Exact.Aux
