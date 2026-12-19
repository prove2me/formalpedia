-- Prove2me | Theorems.hex_e7.hex_7d.Thm_ProperEqExtensive_CLSR_localopt_to_sosp
-- name    : ProperEqExtensive.CLSR.localopt_to_sosp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:59:33.725556+00:00
-- url     : https://prove2.me/theorems/e77d106a-f510-5ae3-8c88-7adeada5ef6b
-- title:
--   Circuit LocalOpt reduces to LocalOpt over $[2^n]$
-- statement:
--   The circuit form of LocalOpt used in the paper reduces to the LocalOpt problem of Kontogiannis–Panageas–Pollatos (Definition 4.1 of arXiv:2604.02285).
--
--   An instance of the first problem is a pair of Boolean circuits $S,V:\{0,1\}^n\to\{0,1\}^n$ (gates: inputs, the constants $0,1$, $\wedge,\vee,\neg$). A solution is a string $v\in\{0,1\}^n$ with
--
--   $$
--   \mathrm{val}\big(V(v)\big)\le \mathrm{val}\big(V(S(v))\big),
--   $$
--
--   where $\mathrm{val}$ reads a bit string in binary. Strings that encode no instance have every string as a solution.
--
--   An instance of the second problem is a pair of Boolean circuits $p,g:[2^n]\to[2^n]$ built from $\wedge,\vee,\neg$ only. A solution is a node $v$ with $p(v)\le p(g(v))$.
--
--   The theorem states that there is a polynomial-time search reduction from the first problem to the second. Both are standard forms of the PLS-complete problem LocalOpt (Johnson–Papadimitriou–Yannakakis 1988), so this is a change of format: $g$ simulates $S$, $p$ simulates $V$, and constant gates are simulated from an input wire.
--
--   **Formalization Note** Search problems are `TetrisHard.Rows.SearchProblem`. The source problem has every string valid and answer set `localOptProblem c`. `CardinalMatching.SearchReduces` requires the image of every valid instance to be a valid target instance, and every target answer to map back to a source answer.
-- source:
--   Johnson, Papadimitriou, Yannakakis 1988 (LocalOpt); Kontogiannis, Panageas, Pollatos, arXiv:2604.02285, Definition 4.1, p.17; used in arXiv:2602.10096v1 Theorem 5.7(3)-(4)

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_11.hex_b0.Def_ConstrSOSP_LocalOpt

namespace ProperEqExtensive.CLSR

theorem localopt_to_sosp :
    CardinalMatching.SearchReduces
      ⟨fun _ => True, fun c y => y ∈ ProperEqExtensive.localOptProblem c⟩ ConstrSOSP.LocalOpt := by
  sorry

end ProperEqExtensive.CLSR
