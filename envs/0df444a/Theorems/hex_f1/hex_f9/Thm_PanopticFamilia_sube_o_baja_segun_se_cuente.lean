-- Prove2me | Theorems.hex_f1.hex_f9.Thm_PanopticFamilia_sube_o_baja_segun_se_cuente
-- name    : PanopticFamilia.sube_o_baja_segun_se_cuente
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:25.15922+00:00
-- url     : https://prove2.me/theorems/f1f91010-41c5-5091-8340-6dd6f7c6a923
-- title:
--   Panoptic Familia: sube o baja segun se cuente
-- statement:
--   Las dos direcciones de una vez, para toda la familia: contando todos los
--   pares un duplicado bueno **sube** la nota, y emparejando uno a uno el mismo
--   duplicado la **baja**. Una métrica que se mueve en direcciones opuestas según
--   cómo se cuente no está midiendo calidad.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticFamilia.lean#L120-L125
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticFamilia.lean#L120-L125

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_3e.hex_d8.Def_PanopticFamilia
set_option autoImplicit true
open PanopticFamilia

theorem PanopticFamilia.sube_o_baja_segun_se_cuente (a b s v : ℝ) (n fp fn : ℕ)
    (ha : 0 < a) (hs : 0 < s) (hd : 0 < den a b n fp fn)
    (hv : m a b s n fp fn < v) :
    m a b s n fp fn < m a b (s + v) (n + 1) fp fn ∧
      m a b s n (fp + 1) fn < m a b s n fp fn := by sorry
