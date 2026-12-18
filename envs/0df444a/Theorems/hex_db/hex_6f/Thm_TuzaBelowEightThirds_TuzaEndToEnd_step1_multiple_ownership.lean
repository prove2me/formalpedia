-- Prove2me | Theorems.hex_db.hex_6f.Thm_TuzaBelowEightThirds_TuzaEndToEnd_step1_multiple_ownership
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.step1_multiple_ownership
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:30.847861+00:00
-- url     : https://prove2.me/theorems/db6f67ce-d2f4-576c-8be6-dc1d6f55d566
-- title:
--   Step 1 Exchange: Augmenting a Multiply Marked Packing Triangle with Mark Loss at Most 7
-- statement:
--   Let $(\mathcal{N}, \mathcal{M}, \mathcal{U})$ be a marked packing in a simple graph $G_0$, and suppose some packing triangle $T \in \mathcal{N}$ owns at least two marks ($|\mathcal{M}_T| + |\mathcal{U}_T| \ge 2$). Then there exists a valid marked packing $(\mathcal{N}', \mathcal{M}', \mathcal{U}')$ in $G_0$ satisfying
--
--   $$
--   |\mathcal{N}'| = |\mathcal{N}| + 1 \quad \text{and} \quad |\mathcal{M}| + |\mathcal{U}| \le |\mathcal{M}'| + |\mathcal{U}'| + 7.
--   $$
--
--   Since $7 \le 9$, this Step 1 reduction inductively eliminates all multiply marked packing triangles while non-decreasing the potential $9|\mathcal{N}| + |\mathcal{M}| + |\mathcal{U}|$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix C, Lemma C.2 (Step 1) (TuzaAppendixC.lean)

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
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}

theorem TuzaBelowEightThirds.TuzaEndToEnd.step1_multiple_ownership (mp : MarkedPacking G₀) {T : Finset V}
    (hTN : T ∈ mp.N) (hge : 2 ≤ markCount mp T) :
    ∃ mp' : MarkedPacking G₀,
      mp'.N.card = mp.N.card + 1 ∧
      mp.M.card + mp.U.card ≤ mp'.M.card + mp'.U.card + 7 := by sorry
