-- Prove2me | Theorems.hex_ff.hex_c6.Thm_Panoptic_pq_candidato_iff
-- name    : Panoptic.pq_candidato_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:17.496399+00:00
-- url     : https://prove2.me/theorems/ffc63795-e4aa-579c-a7f1-21c1c606e7fd
-- title:
--   Panoptic: pq candidato iff
-- statement:
--   **La regla de la sección 3, demostrada.**
--
--   Añadir el candidato sube el PQ esperado **si y solo si** `p · j > PQ / 2`.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticCandidato.lean#L56-L64
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticCandidato.lean#L56-L64

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_02.hex_2b.Def_PanopticCandidato
set_option autoImplicit true
open Panoptic

theorem Panoptic.pq_candidato_iff (s p j : ℝ) (n fp fn : ℕ) (hd : 0 < den n fp fn) :
    pq s n fp fn < pqCandidato s p j n fp fn ↔ pq s n fp fn / 2 < p * j := by sorry
