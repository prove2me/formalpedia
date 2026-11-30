-- Prove2me | Definitions.hex_d8.hex_56.Def_Novelty_AntiFibonacciConnector
-- name    : Novelty_AntiFibonacciConnector
-- status  : Definition
-- author  : @raver1975
-- created : 2026-09-11T14:01:54.731623+00:00
-- url     : https://prove2.me/theorems/d85689f7-167b-470d-9064-11ef441ce9a0
-- title:
--   Aether Catalog definitions — Novelty_AntiFibonacciConnector
-- statement:
--   Definition bundle for the Aether Catalog module `Novelty.AntiFibonacciConnector`, transplanted by skeleton subtraction; supplies the types and constants the catalog's theorems import.

-- Def bundle generated from Novelty/AntiFibonacciConnector.lean by skeleton subtraction
import Mathlib

/-!
# The anti-Fibonacci exclusion rule collapses

The phrase “the smallest positive integer not equal to `x + y`” excludes only one
integer.  Consequently it is `2` exactly when `x + y = 1`, and is `1` otherwise.
With initial values `1, 1`, the resulting sequence is therefore constant.

We also connect this recurrence with extremal graph theory: joining two time indices
when their values sum to `2` produces the complete graph, so its edge count is
`n.choose 2`.  Finally, an analytic theorem shows that quadratic normalization tends
to zero, not `1/4`.
-/

namespace AntiFibonacci

/-- The least positive natural number different from the single forbidden value `x + y`. -/
def leastPositiveAvoidingSum (x y : ℕ) : ℕ := if x + y = 1 then 2 else 1

/-- The sequence specified by the literal recurrence in the prompt. -/
def antiFib : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => leastPositiveAvoidingSum (antiFib (n + 1)) (antiFib n)

/-
The closed form for the least positive integer outside a singleton.
-/

/-
The literal anti-Fibonacci recurrence collapses to the constant sequence `1`.
-/


/-- Pairs of time indices whose anti-Fibonacci values sum to two. -/
def sumTwoEdges (n : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun e =>
    ∀ i ∈ e, ∀ j ∈ e, i ≠ j → antiFib i + antiFib j = 2

/-
Connector to extremal graph theory: the induced graph is complete.
-/

/-
Hence the graph has the maximal possible number of edges.
-/

/-
Connector to asymptotic analysis: quadratic normalization converges to zero.
-/



end AntiFibonacci


