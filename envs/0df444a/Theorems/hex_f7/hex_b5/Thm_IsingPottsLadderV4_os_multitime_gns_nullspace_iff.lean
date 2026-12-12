-- Prove2me | Theorems.hex_f7.hex_b5.Thm_IsingPottsLadderV4_os_multitime_gns_nullspace_iff
-- name    : IsingPottsLadderV4.os_multitime_gns_nullspace_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:40:34.247681+00:00
-- url     : https://prove2.me/theorems/f7b5799e-cab9-5b11-b3ff-788d38f3ae69
-- title:
--   Os multitime gns nullspace iff: Theorem 2b (Exact Multi-Time OS GNS Nullspace Characterization):
-- statement:
--   Theorem 2b (Exact Multi-Time OS GNS Nullspace Characterization):
--       `<F, Θ F>_OS = 0 ↔ (Phi_T(F)(false) = 0 ∧ Phi_T(F)(true) = 0)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.os_multitime_gns_nullspace_iff` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L423-L438

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.os_multitime_gns_nullspace_iff (Wplus F : Bool → Nat → Int) (M : Nat) :
    osPairing Wplus F F M = 0 ↔
    (osBoundaryProj Wplus F M false = 0 ∧ osBoundaryProj Wplus F M true = 0) := by sorry
