-- Prove2me | Theorems.hex_f1.hex_3f.Thm_GalazkaWdowicka2026_counts
-- name    : GalazkaWdowicka2026.counts
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:53:41.511385+00:00
-- url     : https://prove2.me/theorems/f13faa25-83d4-57c0-9ebd-07756bb28941
-- title:
--   Corollary 4.2: paths and cycles (Fibonacci and Lucas counts)
-- statement:
--   With one leaf per base vertex: for $n\ge1$, $\mathrm{cer}(G(P_n))=2n-1$ and $G(P_n)$ has exactly $F_n$ minimum certified dominating sets; for $n\ge3$, $\mathrm{cer}(G(C_n))=2n$ and $G(C_n)$ has exactly $F_{n-1}+F_{n+1}$ of them.
-- source:
--   M. Gałązka, H. Wdowicka, Minimum certified dominating sets in subdivided corona graphs, arXiv:2612.01611v1 (2026), Section 4, Corollary 4.2

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Mathlib

namespace GalazkaWdowicka2026

open Finset

open Classical in
theorem counts :
    (∀ n, 1 ≤ n → cerNum (corona (SimpleGraph.pathGraph n) (fun _ => 1)) = 2 * n - 1 ∧
      minCertCount (corona (SimpleGraph.pathGraph n) (fun _ => 1)) = Nat.fib n) ∧
    (∀ n, 3 ≤ n → cerNum (corona (SimpleGraph.cycleGraph n) (fun _ => 1)) = 2 * n ∧
      minCertCount (corona (SimpleGraph.cycleGraph n) (fun _ => 1)) =
        Nat.fib (n - 1) + Nat.fib (n + 1)) := by sorry

end GalazkaWdowicka2026
