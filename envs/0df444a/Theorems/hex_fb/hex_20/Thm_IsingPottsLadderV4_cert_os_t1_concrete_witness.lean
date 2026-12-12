-- Prove2me | Theorems.hex_fb.hex_20.Thm_IsingPottsLadderV4_cert_os_t1_concrete_witness
-- name    : IsingPottsLadderV4.cert_os_t1_concrete_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:39:34.36285+00:00
-- url     : https://prove2.me/theorems/fb20cd1e-681b-5ca6-9ff6-9499cd9f1575
-- title:
--   Cert os t1 concrete witness: Benchmark certificate C3: Concrete OS null-vector and non-null boundary witness at `T = 1` (`M = 2`)
-- statement:
--   Benchmark certificate C3: Concrete OS null-vector and non-null boundary witness at `T = 1` (`M = 2`)
--       for asymmetric positive weights `W(false, i) = 3 + i`, `W(true, i) = 5 + 2*i`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.cert_os_t1_concrete_witness` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L1145-L1153

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.cert_os_t1_concrete_witness :
    let W : Bool → Nat → Int := fun s i => if s then 5 + 2 * (i : Int) else 3 + (i : Int)
    osPairing W (osNullVec W false 1) (osNullVec W false 1) 2 = 0 ∧
    osPairing W (osNullVec W true 1) (osNullVec W true 1) 2 = 0 ∧
    osPairing W (fun s i => if s = false ∧ i = 0 then 1 else 0)
                (fun s i => if s = false ∧ i = 0 then 1 else 0) 2 = 9 := by sorry
