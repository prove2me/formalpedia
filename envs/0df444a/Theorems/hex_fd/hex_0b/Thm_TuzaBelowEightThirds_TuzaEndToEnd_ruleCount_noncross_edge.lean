-- Prove2me | Theorems.hex_fd.hex_0b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_noncross_edge
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.ruleCount_noncross_edge
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:57:10.395969+00:00
-- url     : https://prove2.me/theorems/fd0b0240-98ad-582c-b714-0777648cffba
-- title:
--   Exact Weight 4 for a Noncrossing Edge Selection Rule
-- statement:
--   Let $V$ be a finite vertex type with decidable equality and let $e \in \mathrm{Sym}^2(V)$ be a non-diagonal unordered pair ($\neg e.\mathrm{IsDiag}$). The two-coloring rule selecting $e$ whenever $e$ is noncrossing has exact scaled firing count
--
--   $$8 \cdot \mathrm{ruleCount}\bigl(\langle e, c \mapsto \neg\mathrm{isCross}(c, e)\rangle\bigr) = 4 \cdot 2^{|V|}.$$
--
--   This exact weight calculation prices every initial rule (taking each edge of $E_{\mathrm{init}} = E_0 \cup \Phi$ when noncrossing) and every multi-source shared-hinge rule ($\omega \ge 2$) at scaled weight $4$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3 and Appendix A.2 / TuzaCore.lean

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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset

theorem TuzaBelowEightThirds.TuzaEndToEnd.ruleCount_noncross_edge {V : Type*} [Fintype V] [DecidableEq V]
    {e : Sym2 V} (he : ¬ e.IsDiag) :
    8 * ruleCount ⟨e, fun c => !isCross c e⟩ = 4 * 2 ^ Fintype.card V := by sorry
