-- Prove2me | Theorems.hex_f9.hex_f4.Thm_Panoptic_den_una_anotacion
-- name    : Panoptic.den_una_anotacion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:50.874625+00:00
-- url     : https://prove2.me/theorems/f9f4d17b-f32b-5dcf-8040-49f93fc2cb6e
-- title:
--   Panoptic: den una anotacion
-- statement:
--   El denominador de PQ contra **un** anotador depende solo de cuántas
--   predicciones y cuántas anotaciones hay: `(m + a)/2`. Los aciertos se cancelan,
--   porque cada uno quita un falso positivo y un falso negativo, que valían ½ cada
--   uno.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticTecho.lean#L82-L86
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticTecho.lean#L82-L86

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_6c.hex_c1.Def_PanopticTecho
set_option autoImplicit true
open Panoptic
open Finset
variable {α : Type*} [DecidableEq α]

theorem Panoptic.den_una_anotacion (tp m a : ℕ) (h1 : tp ≤ m) (h2 : tp ≤ a) :
    den tp (m - tp) (a - tp) = ((m : ℝ) + a) / 2 := by sorry
