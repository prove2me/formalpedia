-- Prove2me | Theorems.hex_e1.hex_77.Thm_BSDParidad_tunnell_par
-- name    : BSDParidad.tunnell_par
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:46.070004+00:00
-- url     : https://prove2.me/theorems/e177035a-2a6b-5b45-87ce-b34f098ac8db
-- title:
--   BSDParidad: tunnell par
-- statement:
--   LOS CUATRO CONTEOS DE TUNNELL SON SIEMPRE PARES, para n impar y a,c
--       PARES POSITIVOS (los cuatro casos reales: (a,c)∈{(2,32),(2,8),(4,32),
--       (4,8)}, todos con a,c pares y positivos). B-paridad-conteos, ahora
--       demostrado por el kernel: la involución σ(x,y,z)=(x,−y,z) no tiene
--       puntos fijos porque un punto fijo exigiría y=0, es decir n=a·x²+c·z² —
--       PAR, contradiciendo que n es impar. Sin puntos fijos,
--       `even_card_of_fixedPointFree_involution` da la paridad directamente.
--       LAS HIPÓTESIS 0<a, 0<c NO las usa la prueba de paridad en sí (el
--       argumento de puntos fijos es puro, no necesita signo) — pero SÍ son
--       necesarias para que `solTunnell` (acotado por Icc(-n,n), no por la
--       ecuación) coincida de verdad con `_representaciones`: con a≤0, por
--       ejemplo, la ecuación no acotaría x y el Finset estaría, silenciosamente,
--       contando solo una FRACCIÓN de las soluciones reales. Se exigen aquí
--       para que el teorema, tal como está enunciado, sea honesto sobre a qué
--       corresponde exactamente.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDParidad.lean#L134-L157
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDParidad.lean#L134-L157

import Mathlib.Tactic
import Definitions.hex_60.hex_50.Def_BSDParidad
set_option autoImplicit true
open BSDParidad

theorem BSDParidad.tunnell_par (a c n : ℤ) (ha : Even a) (hc : Even c) (hn : Odd n) (_hn0 : 0 ≤ n)
    (_ha_pos : 0 < a) (_hc_pos : 0 < c) :
    Even (solTunnell a c n).card := by sorry
