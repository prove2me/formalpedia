-- Prove2me | Theorems.hex_de.hex_89.Thm_OAI_ActualEisensteinCubic_cubicChar_unit_eq_one_of_card_mod_nine
-- name    : OAI.ActualEisensteinCubic.cubicChar_unit_eq_one_of_card_mod_nine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T05:25:37.448041+00:00
-- url     : https://prove2.me/theorems/de891ad6-fd37-4da8-ba70-6267db8d6a80
-- title:
--   Actual Eisenstein Cubic: cubic Char unit eq one of card mod nine
-- statement:
--   The Actual Eisenstein Cubic construction uses the cubic Char unit eq one of card mod nine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/QuadraticNormalization.lean#L242-L275
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/QuadraticNormalization.lean#L242-L275

import Definitions.hex_03.hex_6d.Def_OAI_NumberTheory_DirichletL_GaussSum_QuadraticTrace
import Definitions.hex_c6.hex_a3.Def_OAI_NumberTheory_DirichletL_GaussSum_QuadraticNormalization
set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open OAI.ActualEisensteinCubic

theorem OAI.ActualEisensteinCubic.cubicChar_unit_eq_one_of_card_mod_nine
    (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)
    (hcard : Nat.card (O ⧸ P) % 9 = 1) (u : Oˣ) :
    cubicChar P hgood (Ideal.Quotient.mk P (u : O)) = 1 := by sorry
