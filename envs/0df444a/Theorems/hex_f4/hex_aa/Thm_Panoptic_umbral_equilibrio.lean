-- Prove2me | Theorems.hex_f4.hex_aa.Thm_Panoptic_umbral_equilibrio
-- name    : Panoptic.umbral_equilibrio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:21.877283+00:00
-- url     : https://prove2.me/theorems/f4aa2990-d791-55c0-8619-5a6ba2a473aa
-- title:
--   Panoptic: umbral equilibrio
-- statement:
--   El punto de equilibrio, despejado: con el PQ de operación de la campaña
--   (`≈ 0.35`) el umbral cae en `p·j ≈ 0.175`, y con `j ≈ 0.5` en `p ≈ 0.35`. Es el
--   rango `0.33–0.37` que el informe cita, y explica por qué los dos escalares
--   ajustados a mano ya estaban en el equilibrio del teorema: no había nada que
--   ganar moviéndolos.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticCandidato.lean#L84-L92
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticCandidato.lean#L84-L92

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_02.hex_2b.Def_PanopticCandidato
set_option autoImplicit true
open Panoptic

theorem Panoptic.umbral_equilibrio (s p j : ℝ) (n fp fn : ℕ) (hd : 0 < den n fp fn)
    (hj : 0 < j) :
    pq s n fp fn < pqCandidato s p j n fp fn ↔ pq s n fp fn / (2 * j) < p := by sorry
