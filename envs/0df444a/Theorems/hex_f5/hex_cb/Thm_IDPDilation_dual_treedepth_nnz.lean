-- Prove2me | Theorems.hex_f5.hex_cb.Thm_IDPDilation_dual_treedepth_nnz
-- name    : IDPDilation.dual_treedepth_nnz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:18.606431+00:00
-- url     : https://prove2.me/theorems/f5cb9aa0-befa-5bfe-b8ce-5c92cf244db3
-- title:
--   A matrix of dual treedepth $d$ has at most $d$ nonzeros per column, hence at most $dn$ nonzeros (Koutecký–Lassota–Ligthart, proof of Proposition 11)
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ have dual treedepth at most $d$, i.e. the dual graph of $A$ (rows as vertices, two rows adjacent when they are both nonzero in some column) has treedepth at most $d$. Then every column of $A$ has at most $d$ nonzero entries, and consequently
--
--   $$\#\{(i,j)\in[m]\times[n]: A_{ij}\ne0\}\le d\,n .$$
--
--   In the proof of Proposition 11 this bounds the cost of a matrix-vector product: $Ax$ can be computed with $O(d(n+m))$ arithmetic operations from a sparse representation of $A$.
--
--   **Formalization Note** Dual treedepth is the published definition `IDPDilation.DualTDLe` (recursive characterization of treedepth of the dual graph). The per-column bound holds because the nonzero rows of a column form a clique of the dual graph, and a clique of a graph of treedepth at most $d$ has at most $d$ vertices.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 18, proof of Proposition 11: 'Since the number of nonzero entries of A is at most dn (in the case of bounded dual treedepth) ..., products Ax can be computed in time T_mul = O(d(n+m)).'

import Mathlib
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

namespace IDPDilation

theorem dual_treedepth_nnz {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (d : ℕ)
    (h : DualTDLe A d Finset.univ) :
    (∀ j, ((Finset.univ : Finset (Fin m)).filter (fun i => A i j ≠ 0)).card ≤ d) ∧
    ((Finset.univ : Finset (Fin m × Fin n)).filter (fun ij => A ij.1 ij.2 ≠ 0)).card ≤ d * n := by sorry

end IDPDilation
