-- Prove2me | Theorems.hex_f3.hex_83.Thm_IsingPottsLadderV4_sq_eq_zero_iff
-- name    : IsingPottsLadderV4.sq_eq_zero_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:37:05.391526+00:00
-- url     : https://prove2.me/theorems/f383621a-47d0-59cf-af87-2626d3763854
-- title:
--   Sq eq zero iff (ARR-2026-7PRDH0DHH280HRKH)
-- statement:
--   Formalized theorem `IsingPottsLadderV4.sq_eq_zero_iff` from **From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled Ising Ladders** (`ARR-2026-7PRDH0DHH280HRKH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L38-L51

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.sq_eq_zero_iff (x : Int) : x * x = 0 ↔ x = 0 := by sorry
