-- Prove2me | Theorems.hex_ee.hex_07.Thm_NodeStableProj_Main_prog_general_run
-- name    : NodeStableProj.Main.prog_general_run
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:46:06.468526+00:00
-- url     : https://prove2.me/theorems/ee0763d5-99e5-5701-8614-08f3d2a7b56b
-- title:
--   Projection program on an arbitrary encoding of a graph on {1,…,n}: run specification in O(n + m log m) steps
-- statement:
--   Let `G` be a graph with vertex set `{1,…,n}`, `(vs0, es)` an encoding of `G` (edges in any order and orientation), `vs` any list of length `n`, and `I` an integer memory agreeing with the layout `[D, D̂, n, |es|, vs…, endpoints of es…]` up to address `4+n+2|es|`. Starting the program `progG` with zero registers and pointers, real memory holding `ε` in cell 0, integer memory `I` and tape cursor 0, on every tape `t`, within `72n + 266m + 47·m·⌈log₂ m⌉ + 81` steps (`m = |es|`) the machine reaches a state `st` such that, for some memory `I'` agreeing with `I` below address `4+n`, `MPost' D̂ n (lexEdges G) I' σ st` holds, where `σ` is the final state of the abstract algorithm with threshold `(D+D̂)/2` on `aops n (lexEdges G)`. In words: the machine halts with an output list whose edge set is the abstract algorithm's output on the lexicographically ordered edges of `G`.
-- source:
--   Theorem 3.5, Lemma B.1 and Appendices B and C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 30-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_20.hex_54.Def_NodeStableProj_Main_ReleaseProgCore

open MeasureTheory SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

namespace NodeStableProj.Main

theorem prog_general_run (D Dh n : ℕ) (ε : ℝ) (G : Graph) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hV : G.V = Finset.Icc 1 n) (vs0 : List ℕ) (henc : IsEncoding G vs0 es) (hvs : vs.length = n)
    (I : ℤ → ℤ) (hI : Agree D Dh n vs es I) (t : ℕ → unitInterval) :
    To progG t (72 * n + 266 * es.length + 47 * es.length * Nat.clog 2 es.length + 81)
      (mk 0 (fun _ => 0) (fun _ => 0) (M0f ε) I 0)
      (fun st => ∃ I', (∀ z : ℤ, z < 4 + n → I' z = I z) ∧
        MPost' Dh n (lexEdges G) I'
          (trun D Dh (((D : ℝ) + Dh) / 2) ε t (aops n (lexEdges G)) 0 AS.init) st) := by sorry

end NodeStableProj.Main
