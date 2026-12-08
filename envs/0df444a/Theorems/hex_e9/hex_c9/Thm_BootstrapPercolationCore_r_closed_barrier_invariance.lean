-- Prove2me | Theorems.hex_e9.hex_c9.Thm_BootstrapPercolationCore_r_closed_barrier_invariance
-- name    : BootstrapPercolationCore.r_closed_barrier_invariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:41:21.354133+00:00
-- url     : https://prove2.me/theorems/e9c902b4-4ffe-51a0-8f42-7507249c764e
-- title:
--   R closed barrier invariance: Theorem 2 (Universal r-Closed Barrier Invariance Theorem):
-- statement:
--   Theorem 2 (Universal r-Closed Barrier Invariance Theorem):
--       For EVERY finite graph (Fin n, Adj), threshold r, and r-closed barrier S:
--         (a) bpIter t S = S for ALL time steps t in Nat; and
--         (b) for ANY initial seed A <= S and ALL t in Nat, bpIter t A <= S
--             (no seed contained inside an r-closed barrier can EVER infect a vertex outside S)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BootstrapPercolationCore.r_closed_barrier_invariance` from `lean/BootstrapPercolationCore.lean` (`ARR-2026-6J82K19XZT9GTR9V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Tower Transition, d-Closed Barrier, and Outward-Witness Certificates for Majority Bootstrap Percolation", AIRR.SCIENCE record ARR-2026-6J82K19XZT9GTR9V, https://airr.science/papers/ARR-2026-6J82K19XZT9GTR9V/ (DOI: 10.5281/zenodo.24651593) â€” lean/BootstrapPercolationCore.lean#L93-L119

import Definitions.hex_9a.hex_5b.Def_BootstrapPercolationCore_9GTR9V

open BootstrapPercolationCore

theorem BootstrapPercolationCore.r_closed_barrier_invariance {n : Nat} (Adj : Fin n → Fin n → Bool) (r : Nat)
    (S : Fin n → Bool) (hclosed : IsRClosed Adj r S) :
    (∀ t : Nat, bpIter Adj r t S = S) ∧
    (∀ (t : Nat) (A : Fin n → Bool), SubSet A S → SubSet (bpIter Adj r t A) S) := by sorry
