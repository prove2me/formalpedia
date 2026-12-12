-- Prove2me | Theorems.hex_f1.hex_b2.Thm_IsingPottsLadderV4_cert_ladder_benchmark_x2_y3
-- name    : IsingPottsLadderV4.cert_ladder_benchmark_x2_y3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:39:28.476501+00:00
-- url     : https://prove2.me/theorems/f1b2a28f-8a64-5fd5-b8de-f7c79575b7ef
-- title:
--   Cert ladder benchmark x2 y3: Benchmark certificate C2: Concrete 2-leg Ising ladder `pEvenHom` signs at `x = 2, y = 3`
-- statement:
--   Benchmark certificate C2: Concrete 2-leg Ising ladder `pEvenHom` signs at `x = 2, y = 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.cert_ladder_benchmark_x2_y3` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L1137-L1143

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.cert_ladder_benchmark_x2_y3 :
    pEvenHom 2 1 3 1 9 = -72 ∧
    pEvenHom 2 1 3 1 3 = -24 ∧
    pEvenHom 2 1 3 1 15 = -48 ∧
    pEvenHom 2 1 3 1 27 = 216 := by sorry
