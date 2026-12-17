-- Prove2me | Theorems.hex_f2.hex_91.Thm_WaterFillingMinimax_lemma_7
-- name    : WaterFillingMinimax.lemma_7
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:22:33.937609+00:00
-- url     : https://prove2.me/theorems/f29106f7-71e1-5ea9-85f8-6e38ca251f21
-- title:
--   Lemma 7 — Minimax $\max_i\ell(i)$: water-filling is minimax optimal and $\mathrm{CR}=H_n$ (corrected: $\max$, printed $\min$)
-- statement:
--   Let $n\ge1$. Then:
--   1. water-filling achieves the minimax optimal competitive ratio for minimizing the makespan $\mathrm{Minimax}(\ell)=\max_{i\in[n]}\ell(i)$: $\mathrm{CR}^{\min}_{n,\mathrm{Minimax}}(\mathrm{WF})\le\mathrm{CR}^{\min}_{n,\mathrm{Minimax}}(\mathcal A)$ for every randomized policy $\mathcal A$;
--   2. $\mathrm{CR}^{\min}_{n,\mathrm{Minimax}}(\mathrm{WF})=H_n=\sum_{i\le n}1/i$.
--
--   Differences from the source:
--   - correction: Minimax(ℓ) = min_{i∈[n]} ℓ(i) → minimaxObj n ℓ = max_{i} ℓ(i); reason: typo: the proof (p. 38) divides by ℓ(n), the maximum of a sorted ℓ, and calls the objective convex; Section 2.2.1 lists makespan max_i x[i] as Schur-convex; with min the ratio would be 1/n (Lemma 6), not H_n
--   - reading: water-filling achieves the minimax optimal competitive ratio → CR(A) ≤ CR(WF) (max) / CR(WF) ≤ CR(A) (min) for every randomized policy A against the oblivious adversary; reason: the paper derives the clause from Corollary 2 (oblivious, randomized policies), p. 35-39
--   - encoding: CR^max_{n,f}(A) = largest α with Reg^max_{(n,:,:),α,f}(A) ≤ 0 (CR^min: smallest α with Reg^min ≤ 0) → crMax = sSup, crMin = sInf in EReal of {α > 0 | Reg ≤ 0}; reason: the paper's largest/smallest α as sup/inf (it need not be attained); EReal so an empty set is ⊥ (max) or ⊤ (min) instead of a real junk 0
--   - encoding: n ∈ ℕ → 1 ≤ n; reason: the paper's ℕ starts at 1 (for n = 0 there is no request sequence and no ratio)
--   - encoding: randomized policies on any probability space → seed space Ω : Type u for a universe u; reason: Lean universe bookkeeping; same policies
--   - encoding: Reg of a deterministic policy (WF) → detRegMax/detRegMin: the randomized regret on the one-point space Unit with the Dirac measure; reason: a deterministic policy is the randomized policy with a trivial seed space
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Lemma 7, p. 37

import Mathlib
import Definitions.hex_e1.hex_9f.Def_WaterFillingMinimax_Regret

universe u

open Finset MeasureTheory RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Lemma 7** (Minimax Competitive Ratio; Banerjee, Deo-Campo Vuong and Kleinberg,
*Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Lemma 7, p. 37), with the
objective's typo repaired (corrected: `max`, printed `min`). For any number of offline nodes
`n`, water-filling achieves the minimax optimal competitive ratio for minimizing
`Minimax(ℓ) = max_{i ∈ [n]} ℓ(i)`, and `CR^min_{n,Minimax}(WF) = H_n`.

Formalization Note (correction): the printed objective is `min_{i ∈ [n]} ℓ(i)`. The proof (p. 38)
divides by `ℓ(n)`, the maximum of a sorted `ℓ`, calls the objective convex, and Section 2.2.1
lists makespan `max_i x[i]` as Schur-convex; with `min` the ratio would be `1/n`. `n ≥ 1`.
"Minimax optimal" is `CR^min(WF) ≤ CR^min(A)` for every randomized policy against the oblivious
adversary; `CR^min` is the infimum, in `EReal`, of the `α > 0` with `Reg^min ≤ 0` (`⊤` if none).
`H_n = Σ_{i ≤ n} 1/i`. -/
theorem lemma_7 (n : ℕ) (hn : 1 ≤ n) :
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → PolicyFn n), IsRandPolicy μ A →
        detCrMin n (minimaxObj n) wfPolicy ≤ crMin n (minimaxObj n) μ A) ∧
    detCrMin n (minimaxObj n) wfPolicy = ((harm n : ℝ) : EReal) := by sorry

end WaterFillingMinimax
