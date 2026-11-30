-- Prove2me | Theorems.hex_e6.hex_72.Thm_ChenCapacityTerminals_Exact_AppB_h2_instance_counts
-- name    : ChenCapacityTerminals.Exact.AppB.h2_instance_counts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:42:30.66375+00:00
-- url     : https://prove2.me/theorems/e672f4c8-4a8f-5dea-8428-4729df190d8a
-- title:
--   Proposition B.1 at $h=2$: $n=15878$ vertices, a 1472-vertex shore of cost 64, and 96 guide entries
-- statement:
--   This checks the counting formulas of Proposition B.1 of the source against the materialized instance reported in its Appendix C: "A full instance of Proposition B.1 at $h=2$ has 15,878 vertices and 416,458 arcs. Its 1,472-vertex shore costs 64, has 96 guide entries, and receives no terminal under any of the three marking rules."
--
--   Take $h=2$ in the construction of Proposition B.1. Then:
--   - $d=2^{h+2}=16$, $k=2d=32$ copies, and $L=4d=64$;
--   - before padding, $N=4d+2+k\bigl(d+h(11d+1)\bigr)=11906$ vertices;
--   - padding sets have $s=h+2$ vertices, and there are $g=\lfloor N/(d-s)\rfloor+1=993$ of them;
--   - in total, $n=N+gs$ vertices.
--
--   The formulas give:
--   1. the shore $X$ costs $2k=L=64$;
--   2. $|X|=2d\bigl((h+1)d-2\bigr)=1472$;
--   3. the guide has $2d(h+1)=96$ entries into $X$;
--   4. $n=15878$, and $n<gd$, so the $g$ padding sources exceed $n/d$.
--
--   Items 1 to 3 and the vertex count reproduce the Appendix C figures exactly.
--
--   **Formalization Note.** All quantities are natural numbers, and the statement is a closed arithmetic check. The general formulas are `ChenCapacityTerminals.Exact.AppB.vertex_and_circulation_counts`, `ChenCapacityTerminals.Exact.AppB.padding_and_marks` and `ChenCapacityTerminals.Exact.AppB.optimal_side_size_and_entry_ratio`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix C 'Adversarial optima' (p. 16): 'A full instance of Proposition B.1 at h = 2 has 15,878 vertices ... Its 1,472-vertex shore costs 64, has 96 guide entries'; formulas of Proposition B.1 and its proof (pp. 14-15).

import Mathlib.Tactic

set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.AppB

theorem h2_instance_counts :
    -- Proposition B.1 at h = 2: d = 2^(h+2), k = 2d copies, L = 4d
    let h : ℕ := 2
    let d : ℕ := 2 ^ (h + 2)
    let k : ℕ := 2 * d
    let L : ℕ := 4 * d
    -- vertex count before padding, padding sets of size s = h + 2, and their number g
    let N : ℕ := 4 * d + 2 + k * (d + h * (11 * d + 1))
    let s : ℕ := h + 2
    let g : ℕ := N / (d - s) + 1
    let n : ℕ := N + g * s
    -- the shore X costs 2k = L = 64, has 2d((h+1)d - 2) = 1472 vertices and 2d(h+1) = 96 guide entries,
    -- and the whole instance has n = 15878 vertices, with more than n/d padding sources
    d = 16 ∧ 2 * k = L ∧ L = 64 ∧ 2 * d * ((h + 1) * d - 2) = 1472 ∧ 2 * d * (h + 1) = 96 ∧
      N = 11906 ∧ g = 993 ∧ n = 15878 ∧ n < g * d := by sorry

end ChenCapacityTerminals.Exact.AppB
