-- Prove2me | Theorems.hex_dd.hex_a2.Thm_HADA_block_dp
-- name    : HADA.block_dp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:11:13.811131+00:00
-- url     : https://prove2.me/theorems/dda2ef81-8687-5099-899d-bcd377ea3441
-- title:
--   Theorem 3.7: privacy of the transcript with respect to one block
-- statement:
--   Fix all blocks except block $j$ and the query source. The law of the full transcript, as a function of block $j$, is $(\varepsilon,\delta)$-differentially private with respect to replacing one sample, whenever
--   $$\varepsilon\ge\varepsilon_0\sqrt{2C_j\ln(1/\delta)}+C_j\varepsilon_0^2/2,$$
--   where $C_j$ is the number of components reading block $j$ (Equation (15)) and $\varepsilon_0=3\lceil(16/n_j)/\gamma\rceil/\sigma$ is the privacy of each of them (sensitivity $16/n_j$ by Lemma 3.6).
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Theorem 3.7, pp.24–25

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs
import Definitions.hex_8b.hex_ca.Def_ContinualCounting_IsApproxDP
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- **Theorem 3.7 (privacy).** With the other blocks fixed, the transcript is `(ε, δ)`-DP with
respect to block `j` whenever `ε` dominates the advanced composition bound for `compCount prm j`
components that are each `eps0 prm j`-DP. -/
theorem block_dp {X : Type} [Fintype X] (prm : Prm) (Q : List ℤ → StatisticalQuery X)
    (S : (j : Fin prm.p) → Fin (prm.n j) → X) (j : Fin prm.p)
    (hσ : 1 ≤ prm.σ) (hγ : 0 < prm.γ) (hn : 1 ≤ prm.n j)
    (δ ε : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : eps0 prm j * Real.sqrt (2 * compCount prm j * Real.log (1 / δ)) +
      compCount prm j * eps0 prm j ^ 2 / 2 ≤ ε) :
    ContinualCounting.IsApproxDP PrivLearn.Generic.Neighbors
      (fun s => Measure.map (trans prm (Function.update S j s) Q) (seedMeas prm)) ε δ := by sorry

end HADA
