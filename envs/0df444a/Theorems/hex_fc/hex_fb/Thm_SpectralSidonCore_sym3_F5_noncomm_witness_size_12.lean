-- Prove2me | Theorems.hex_fc.hex_fb.Thm_SpectralSidonCore_sym3_F5_noncomm_witness_size_12
-- name    : SpectralSidonCore.sym3_F5_noncomm_witness_size_12
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:06:33.535473+00:00
-- url     : https://prove2.me/theorems/fcfb60f0-69db-5224-8295-5babd39632a6
-- title:
--   Sym3 F5 noncomm witness size 12: Theorem 16 (Exact Non-Commutative Witness in Sym_3(F_5), Size 12 > 9 > 7):
-- statement:
--   Theorem 16 (Exact Non-Commutative Witness in Sym_3(F_5), Size 12 > 9 > 7):
--       Achieves 78 distinct cubic characteristic polynomials out of 125, strictly surpassing both
--       the split-diagonal ceiling (7) and the elliptic-torus ceiling (9).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralSidonCore.sym3_F5_noncomm_witness_size_12` from `src/lean/SpectralSidonCore.lean` (`ARR-2026-08GAV9156R811SFS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean#L446-L454

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem SpectralSidonCore.sym3_F5_noncomm_witness_size_12 :
    allPairsDistinctSym3 5
      [[0, 0, 2, 3, 4, 2], [0, 0, 3, 1, 0, 0], [0, 3, 4, 1, 4, 1], [0, 4, 2, 0, 4, 0],
       [1, 0, 2, 0, 1, 2], [1, 2, 3, 1, 3, 4], [2, 1, 1, 4, 0, 3], [2, 1, 4, 3, 3, 2],
       [2, 2, 3, 1, 1, 0], [4, 0, 1, 4, 4, 3], [4, 1, 2, 1, 4, 3], [4, 4, 0, 1, 0, 1]] = true := by sorry
