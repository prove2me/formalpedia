-- Prove2me | Theorems.hex_dc.hex_b2.Thm_TuzaBelowEightThirds_TuzaEndToEnd_fourFace_common_subset_base
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.fourFace_common_subset_base
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:53:46.754178+00:00
-- url     : https://prove2.me/theorems/dcb23f70-315a-5d07-9eb0-f16a837b3dac
-- title:
--   Edges common to all three options of a four-face domain lie in its base cover
-- statement:
--   Let $\mathrm{fc} : \mathrm{FourFaceCase}(V, T_1, T_2, T_3, T_4)$ be a classified four-face domain with planned base cover set $\mathrm{fourFaceBase}(\mathrm{fc})$ (equal to $\{vc, wd\}$ in Case 1, $\{vc, vx, cx, wd\}$ in Case 2, and $\{vc, vd\}$ in Case 3) and the three 2-triangle packing options $\{T_1, T_3\}$, $\{T_1, T_4\}$, and $\{T_2, T_4\}$. For every edge $e \in \mathrm{Sym}^2(V)$,
--
--   $$
--   e \in \bigl(E(T_1) \cup E(T_3)\bigr) \cap \bigl(E(T_1) \cup E(T_4)\bigr) \cap \bigl(E(T_2) \cup E(T_4)\bigr) \implies e \in \mathrm{fourFaceBase}(\mathrm{fc}).
--   $$
--
--   This property guarantees that the global base edge set $S_0$ in the regional cover proof captures every single edge common to all options of any four-face domain, so no single edge outside $S_0$ can hit every option of another domain.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix A (TuzaAppendixA.lean)

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.fourFace_common_subset_base {T₁ T₂ T₃ T₄ : Finset V}
    (fc : FourFaceCase V T₁ T₂ T₃ T₄) {e : Sym2 V}
    (h13 : e ∈ triEdges T₁ ∪ triEdges T₃)
    (h14 : e ∈ triEdges T₁ ∪ triEdges T₄)
    (h24 : e ∈ triEdges T₂ ∪ triEdges T₄) :
    e ∈ fourFaceBase fc := by sorry
