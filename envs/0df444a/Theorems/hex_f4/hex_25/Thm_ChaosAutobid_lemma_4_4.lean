-- Prove2me | Theorems.hex_f4.hex_25.Thm_ChaosAutobid_lemma_4_4
-- name    : ChaosAutobid.lemma_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:09.294777+00:00
-- url     : https://prove2.me/theorems/f4258b3b-88ba-5eeb-8743-1237b4715940
-- title:
--   Lemma 4.4 (corrected: m ≠ 1/η) — the map of (7) under (9) has negative Schwarzian derivative
-- statement:
--   **Lemma 4.4** (corrected at the critical point). For every learning rate $\eta > 0$ and $v > 1$, the map of (7) under (9) is $F(m) = m e^{\eta(v-m)}$ for $m > 0$, and $G(m) = m e^{\eta(v-m)}$ has negative Schwarzian derivative $S_G(m) < 0$ at every $m \ge 0$ with $m \ne 1/\eta$.
--
--   Differences from the source:
--   - correction: S_F(m) < 0 for any m ≥ 0 → S_G(m) < 0 for every m ≥ 0 with m ≠ 1/η; reason: at m = 1/η, F′(m) = 0 and the Schwarzian is undefined (Lean's x/0 = 0 would give S = 0, so the printed claim is false there); the proof itself concludes 'for any m ≠ 1/η'. Excluded case: the critical point m = 1/η
--   - reading: S_F of the map of (7) under (9) on m ≥ 0 → S_G of the closed form G(m) = m e^{η(v − m)} (a smooth function on ℝ), with the clause F(m) = G(m) for every m > 0; reason: the auction defines F for positive multipliers; G is its smooth extension, equal to F near every m > 0, and at m = 0 its derivatives are the paper's one-sided ones
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, Lemma 4.4, p. 18 (PDF 20); proof p. 40 (PDF 42)

import Mathlib
import Definitions.hex_b0.hex_f6.Def_ChaosAutobid_Discrete

namespace ChaosAutobid

/-- **Lemma 4.4** (corrected at the critical point) (arXiv:2602.09118v1, p. 18, PDF 20; proof p. 40,
PDF 42): for every learning rate `η > 0` and `v > 1`, the map of (7) under (9) is
`F(m) = m e^{η(v − m)}` for `m > 0`, and its smooth extension `G(m) = m e^{η(v − m)}` has negative
Schwarzian derivative `S_G(m) < 0` at every `m ≥ 0` with `m ≠ 1/η`.

**Formalization Note** The page says "for any `m ≥ 0`"; at `m = 1/η` the derivative vanishes and
`S_G` is undefined (Lean's `x / 0 = 0` would give `0`), so that point is excluded, as in the proof's
last line. -/
theorem lemma_4_4 (η : ℝ) (hη : 0 < η) (v : ℝ) (hv : 1 < v) :
    (∀ m : ℝ, 0 < m → map9 v hv η m = m * Real.exp (η * (v - m))) ∧
    ∀ m : ℝ, 0 ≤ m → m ≠ 1 / η →
      schwarzian (fun x => x * Real.exp (η * (v - x))) m < 0 := by sorry

end ChaosAutobid
