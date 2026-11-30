-- Prove2me | Theorems.hex_df.hex_a5.Thm_OnlineRealSampling_Exact_Aux_sample_local
-- name    : OnlineRealSampling.Exact.Aux.sample_local
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:58.51+00:00
-- url     : https://prove2.me/theorems/dfa591cf-633e-56bb-8e36-36cf36b24a6e
-- title:
--   Locality of Sample
-- statement:
--   Let $(X,(Z',M'))\leftarrow\mathrm{Sample}(F,(Z,M),\Delta)$ (Algorithm 3) be run on the fair-bit stream $\omega$ and suppose it halts, having read $T$ fresh bits. Then running it on any stream $\omega'$ that agrees with $\omega$ on the first $T$ positions gives exactly the same outcome (output, recycled state, Recycle quantities and resources).
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Algorithm 3, p. 9

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- Locality of `Sample`: a halted call depends only on the `T` fair bits it has read. -/
theorem sample_local (w : ℕ) (O : OracleAccess) (Z M Δ : ℕ) (ω ω' : ℕ → Bool) (out : SampleOut)
    (h : sampleRun w O Z M Δ ω = some out) (hω : ∀ j, j < out.T → ω' j = ω j) :
    sampleRun w O Z M Δ ω' = some out := by sorry
end OnlineRealSampling.Exact.Aux
