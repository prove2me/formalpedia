-- Prove2me | Theorems.hex_ed.hex_06.Thm_ConstGapCircuits_CG_clifford_closure_edges
-- name    : ConstGapCircuits.CG.clifford_closure_edges
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:01:47.655246+00:00
-- url     : https://prove2.me/theorems/ed06c4ba-c53b-5c17-a7ab-499d6f77f432
-- title:
--   Nearest-neighbour two-qubit Clifford groups generate the Clifford group
-- statement:
--   For $n\ge2$ the local Clifford groups $\mathrm{LCl}(\{j,j+1\},n)$, $0\le j\le n-2$, together generate the special Clifford group $\mathrm{Cl}(n)$. This generation is needed for Theorem 2.7 of the source, where the common invariant vectors of the chain projectors $\Pi(\rho|\mathrm{Cl}_{j,j+1})$ must be the $\mathrm{Cl}(n)$-invariant vectors.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Theorem 2.7 and Theorem 2.14

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.clifford_closure_edges (n : ℕ) (hn : 2 ≤ n) :
    Subgroup.closure (⋃ j : Fin (n - 1), ((localClifford (edgeSupport n j)).toSubgroup : Set (Cl n))) = ⊤ := by sorry

end ConstGapCircuits
