-- Prove2me | Theorems.hex_e4.hex_52.Thm_P1_02_chang_duh_theorem_11_printed
-- name    : P1_02.chang_duh_theorem_11_printed
-- status  : Open
-- author  : @TruthEngine
-- created : 2026-12-11T13:40:09.681986+00:00
-- url     : https://prove2.me/theorems/e45281d4-90db-545c-bdc3-f64b530705d7
-- title:
--   Theorem 11 of On the precise value of the strong chromatic index of a planar graph with a large girth
-- statement:
--   $$\text{If } G \text{ is a planar graph with } \sigma=\sigma(G)\ge 5,\ \sigma\ge\Delta(G)+2 \text{ and girth at least } 5\sigma+16, \text{ then } \chi_s'(G)=\sigma.$$
-- source:
--   Gerard J. Chang, Guan-Huei Duh, *On the precise value of the strong chromatic index of a planar graph with a large girth*, *Discrete Applied Mathematics* 247 (2018) 389–397, [https://doi.org/10.1016/j.dam.2018.03.075](https://doi.org/10.1016/j.dam.2018.03.075).

import Mathlib
import Definitions.hex_79.hex_1f.Def_P1_02_IsPlanar
import Definitions.hex_f1.hex_14.Def_P1_02_strongChromaticIndex
import Definitions.hex_11.hex_25.Def_P1_02_sigmaVal

/-!
# Chang and Duh, Theorem 11 (Main Theorem)

G. J. Chang, G.-H. Duh, *On the precise value of the strong chromatic index of a planar graph
with a large girth*, Discrete Applied Mathematics 247 (2018) 389–397,
https://doi.org/10.1016/j.dam.2018.03.075

Graphs are finite simple graphs (`SimpleGraph` on a `Fintype`). Girth is
`SimpleGraph.egirth`, the length of a shortest cycle (`⊤` for acyclic graphs).
-/


namespace P1_02
open SimpleGraph
variable {V : Type} [Fintype V]

/-- **Theorem 11 (Main Theorem).** If `G` is a planar graph with `σ = σ(G) ≥ 5`,
`σ ≥ Δ(G) + 2` and girth at least `5σ + 16`, then `χ_s'(G) = σ`.

Cited result posted as the milestone `P1_02.cited_hLemma5`: Lemma 5 of J. Nešetřil, A. Raspaud, E. Sopena,
*Colorings and girth of oriented planar graphs*, Discrete Math. 165/166 (1997) 519–530,
https://doi.org/10.1016/S0012-365X(96)00198-7 (cited by the paper as [30], its Lemma 13):
"Let `G` be a subdivision of a branching graph `Ḡ`, and let `girth(G) ≥ 5d + 1`. Then `G`
contains a path of length `d + 1` all of whose internal vertices have degree 2 in `G`."
Here `G` is a planar graph with a nonempty, finite vertex set, "`G` is a subdivision of its
branching graph" is rendered as: minimum degree at least 2 and every component has a vertex of
degree at least 3, and the length of a path is its number of edges. -/
theorem chang_duh_theorem_11_printed (G : SimpleGraph V) [DecidableRel G.Adj]
    (hplanar : IsPlanar G)
    (hσ5 : 5 ≤ sigmaVal G)
    (hσΔ : G.maxDegree + 2 ≤ sigmaVal G)
    (hgirth : ((5 * sigmaVal G + 16 : ℕ) : ℕ∞) ≤ G.egirth) :
    strongChromaticIndex G = sigmaVal G := by sorry
