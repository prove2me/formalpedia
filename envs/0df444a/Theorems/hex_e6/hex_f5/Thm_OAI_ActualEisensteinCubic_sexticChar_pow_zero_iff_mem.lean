-- Prove2me | Theorems.hex_e6.hex_f5.Thm_OAI_ActualEisensteinCubic_sexticChar_pow_zero_iff_mem
-- name    : OAI.ActualEisensteinCubic.sexticChar_pow_zero_iff_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:35:31.385697+00:00
-- url     : https://prove2.me/theorems/e6f5aa69-be17-4ba9-a821-d640bb558509
-- title:
--   Actual Eisenstein Cubic: sextic Char pow zero iff mem
-- statement:
--   The Actual Eisenstein Cubic construction uses the sextic Char pow zero iff mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/FiniteFourier.lean#L1401-L1407
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/FiniteFourier.lean#L1401-L1407

import Definitions.hex_af.hex_13.Def_OAI_NumberTheory_DirichletL_Arithmetic_EisensteinIdeals
import Definitions.hex_8f.hex_15.Def_OAI_NumberTheory_DirichletL_Mellin_LogProfiles
import Definitions.hex_3e.hex_a6.Def_OAI_NumberTheory_DirichletL_GaussSum_FiniteFourier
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
open OAI.ActualEisensteinCubic

theorem OAI.ActualEisensteinCubic.sexticChar_pow_zero_iff_mem (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (j : ℕ) (a : O) :
    (sexticChar P hgood ^ j) (Ideal.Quotient.mk P a) = 0 ↔ a ∈ P := by sorry
