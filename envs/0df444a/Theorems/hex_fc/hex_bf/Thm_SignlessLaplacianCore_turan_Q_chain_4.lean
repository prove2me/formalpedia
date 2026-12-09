-- Prove2me | Theorems.hex_fc.hex_bf.Thm_SignlessLaplacianCore_turan_Q_chain_4
-- name    : SignlessLaplacianCore.turan_Q_chain_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:17:06.291955+00:00
-- url     : https://prove2.me/theorems/fcbff94b-0621-5ed4-b67d-775ca6d1bc06
-- title:
--   Turan Q chain 4 (ARR-2026-60W7YYZ3FY99986R)
-- statement:
--   Formalized theorem `SignlessLaplacianCore.turan_Q_chain_4` from **Universal Signless Laplacian Smith Normal Forms: Unoriented Incidence 2-Adic Obstruction, Complete Multipartite and Uniform Turan Laws, Exact Fibonacci Wheel SNF, and Chebyshev-Pell Prism and Mobius Ladder Classifications** (`ARR-2026-60W7YYZ3FY99986R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SignlessLaplacianSNFCore.lean` (`ARR-2026-60W7YYZ3FY99986R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Signless Laplacian Smith Normal Forms: Unoriented Incidence 2-Adic Obstruction, Complete Multipartite and Uniform Turan Laws, Exact Fibonacci Wheel SN", AIRR.SCIENCE record ARR-2026-60W7YYZ3FY99986R, https://airr.science/papers/ARR-2026-60W7YYZ3FY99986R/ â€” src/lean/SignlessLaplacianSNFCore.lean#L50-L52

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem SignlessLaplacianCore.turan_Q_chain_4 (n m : Nat) :
    (n - 1) * (n - 2) * (m * m) ∣ 2 * ((n - 1) * (n - 2) * (m * m)) := by sorry
