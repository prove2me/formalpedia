-- Prove2me | Theorems.hex_e2.hex_06.Thm_Panoptic_card_inter_gt_of_iou
-- name    : Panoptic.card_inter_gt_of_iou
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:20.086559+00:00
-- url     : https://prove2.me/theorems/e20653c5-a59a-5798-aa6f-e5e398a46a54
-- title:
--   Panoptic: card inter gt of iou
-- statement:
--   Solapar más de la mitad con `A` obliga a ocupar más de la mitad de `P`.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticTecho.lean#L47-L57
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticTecho.lean#L47-L57

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_6c.hex_c1.Def_PanopticTecho
set_option autoImplicit true
open Panoptic
open Finset
variable {α : Type*} [DecidableEq α]

theorem Panoptic.card_inter_gt_of_iou (P A : Finset α) (h : (1 : ℝ) / 2 < iou P A) :
    (P.card : ℝ) < 2 * ((P ∩ A).card : ℝ) := by sorry
