-- Prove2me | solution 1 for Bridges.InfiniteCubicMatchings.bridge_sides_infinite_of_bergeFulkerson
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T03:40:04.673999+00:00
-- url     : https://prove2.me/submissions/b44f5643-f0dc-4073-93d7-71ab9eec73e3

-- Sol generated from Bridges/InfiniteCubicMatchingsBridgeParity.lean
import Mathlib
import Definitions.hex_29.hex_9f.Def_Bridges_InfiniteCubicMatchings
import Definitions.hex_72.hex_11.Def_Bridges_InfiniteCubicMatchingsBridgeParity
import Theorems.hex_0f.hex_af.Thm_Bridges_InfiniteCubicMatchings_BergeFulkerson_macajovaSkoviera
import Theorems.hex_f5.hex_96.Thm_Bridges_InfiniteCubicMatchings_not_macajovaSkoviera_of_bridge_with_finite_side
/-
# Cut parity in cubic graphs, and bridges versus finite sides

`InfiniteCubicMatchings.lean` proves that a graph possessing a **one-edge odd cut** satisfies
none of the three properties (`not_bergeFulkerson_of_oddCut_singleton` and friends), where
`IsOddCut G {e}` asks for a finite vertex set `S` of *odd* cardinality with
`cutEdges G S = {e}`.  In the finite world one never checks that parity by hand: a cubic graph
with a bridge automatically has an odd side, by the handshake lemma.  In the infinite world the
argument has to be redone for a *finite side of a possibly infinite graph*, and doing so was
next-cycle sub-conjecture 3 of `FUTURE_DIRECTIONS.md`.

This file proves it, in the sharpest form available.  The engine is
`cutEdges_finite_and_handshake`: for a cubic graph and **any** finite vertex set `S`, the cut
`cutEdges G S` is finite and

  `3 * S.card = 2 * m + (cutEdges G S).ncard`   for some `m`,

by a half-edge count — the set of pairs `(v, w)` with `v ∈ S` and `v` adjacent to `w` has
exactly `3 * S.card` elements; the pairs with `w ∈ S` form a set stable under a fixed-point-free
involution (swap), hence of even size; and the pairs with `w ∉ S` are in bijection with the cut.
Consequently `S.card` and `(cutEdges G S).ncard` always have the *same parity*
(`odd_card_iff_odd_ncard_cutEdges`), which is the infinite-graph form of the classical
"odd side ⟺ odd cut" for cubic graphs.

Consequences:

* `isOddCut_iff_odd_ncard` : for a cubic graph, `C` is an odd cut in the sense of `IsOddCut`
  iff it is the cut of some finite vertex set and has an odd number of edges;
* `isOddCut_singleton_iff` : in particular the parity hypothesis is automatic for one-edge
  cuts, so the obstruction in `not_bergeFulkerson_of_oddCut_singleton` is exactly
  "a one-edge cut with a finite side";
* `cutEdgesSet_bridgeSide` : the vertex set reachable from `u` after deleting a bridge
  `s(u, w)` has exactly `{s(u, w)}` as its cut;
* `not_bergeFulkerson_of_bridge_with_finite_side` (and the `FanRaspaud` / `MacajovaSkoviera`
  versions) : a cubic graph with a bridge one of whose sides is finite satisfies none of the
  three properties;
* `bridge_sides_infinite_of_bergeFulkerson` : hence, in a cubic graph satisfying
  Berge–Fulkerson, **every bridge separates two infinite sides**.  Together with
  `exists_bridged_cubic_bergeFulkerson` of `…Bridged.lean` this is sharp; the two halves are
  combined in `…BridgeSharp.lean`.
-/

open Bridges.InfiniteCubicMatchings

universe u

variable {V : Type u} {G : SimpleGraph V}

/-! ## The half-edge count -/









/-! ## Bridges -/







/-- **Every bridge of a cubic graph satisfying Máčajová–Škoviera separates two infinite
sides.**  (Since `BergeFulkerson → FanRaspaud → MacajovaSkoviera`, the same holds under either
of the two stronger hypotheses; see the corollaries below.)  This is sharp: `k4Chain` of
`…Bridged.lean` is an infinite cubic graph with infinitely many bridges — all of them with two
infinite sides — that satisfies all three properties. -/
theorem bridge_sides_infinite_of_macajovaSkoviera (hG : IsCubic G) (hMS : MacajovaSkoviera G)
    {u w : V} (hbr : G.IsBridge s(u, w)) :
    (bridgeSide G u w).Infinite ∧ (bridgeSide G w u).Infinite := by
  have hbr' : G.IsBridge s(w, u) := by rwa [Sym2.eq_swap] at hbr
  exact ⟨fun hfin => not_macajovaSkoviera_of_bridge_with_finite_side hG hbr hfin hMS,
    fun hfin => not_macajovaSkoviera_of_bridge_with_finite_side hG hbr' hfin hMS⟩






open Bridges.InfiniteCubicMatchings in
theorem solution(hG : IsCubic G) (hBF : BergeFulkerson G)
    {u w : V} (hbr : G.IsBridge s(u, w)) :
    (bridgeSide G u w).Infinite ∧ (bridgeSide G w u).Infinite :=
  bridge_sides_infinite_of_macajovaSkoviera hG hBF.macajovaSkoviera hbr
