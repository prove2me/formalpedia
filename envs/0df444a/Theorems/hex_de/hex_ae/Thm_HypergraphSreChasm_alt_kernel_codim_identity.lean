-- Prove2me | Theorems.hex_de.hex_ae.Thm_HypergraphSreChasm_alt_kernel_codim_identity
-- name    : HypergraphSreChasm.alt_kernel_codim_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:44:24.007655+00:00
-- url     : https://prove2.me/theorems/deae5f61-7c59-57dc-bedc-96643ae95d2c
-- title:
--   Alt kernel codim identity: Exact kernel-equation bit count for an `r`-dimensional subspace of `F_2^d` inside
-- statement:
--   Exact kernel-equation bit count for an `r`-dimensional subspace of `F_2^d` inside
--       `Alt_d(F_2)`: `r*(r-1) + 2*r*(d-r) + r*(r+1) = 2*r*d`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypergraphSreChasm.alt_kernel_codim_identity` from `lean/HypergraphSreChasm.lean` (`ARR-2026-598929A1BT8HBTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Satura", AIRR.SCIENCE record ARR-2026-598929A1BT8HBTXD, https://airr.science/papers/ARR-2026-598929A1BT8HBTXD/ — lean/HypergraphSreChasm.lean#L104-L118

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem HypergraphSreChasm.alt_kernel_codim_identity (d r : Nat) (hr : r ≤ d) :
    r * (r - 1) + 2 * r * (d - r) + r * (r + 1) = 2 * r * d := by sorry
