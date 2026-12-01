-- Prove2me | Theorems.hex_e4.hex_ae.Thm_Panoptic_empata_con_dos_en_un_medio
-- name    : Panoptic.empata_con_dos_en_un_medio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:30.826756+00:00
-- url     : https://prove2.me/theorems/e4aeb74e-eb51-5a09-b817-5e13f9e7dff7
-- title:
--   Panoptic: empata con dos en un medio
-- statement:
--   **Con `≥ 1/2` la unicidad se rompe.**
--
--   `P = {1,2,3,4}` alcanza exactamente el umbral con `A = {1,2}` y con `B = {3,4}`,
--   que son disjuntas. Luego la desigualdad **estricta** de `empareja_a_lo_sumo_una`
--   no es una comodidad de la demostración: es necesaria.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticUmbral.lean#L49-L56
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticUmbral.lean#L49-L56

import Definitions.hex_6c.hex_c1.Def_PanopticTecho
import Definitions.hex_94.hex_99.Def_PanopticUmbral
set_option autoImplicit true
open Panoptic
open Finset

theorem Panoptic.empata_con_dos_en_un_medio :
    ∃ (P A B : Finset ℕ), Disjoint A B ∧ (1 : ℝ) / 2 ≤ iou P A ∧ (1 : ℝ) / 2 ≤ iou P B := by sorry
