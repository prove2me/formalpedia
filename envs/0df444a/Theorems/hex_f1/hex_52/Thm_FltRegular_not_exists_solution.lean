-- Prove2me | Theorems.hex_f1.hex_52.Thm_FltRegular_not_exists_solution
-- name    : FltRegular.not_exists_solution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:14:00.914218+00:00
-- url     : https://prove2.me/theorems/f1526b5f-9488-408b-a2d1-b55c8ffa3754
-- title:
--   Flt Regular: not exists solution
-- statement:
--   The Flt Regular construction uses the not exists solution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/flt-regular/blob/69c70f28505f8431496e0cf4b158b97b1863cced/FltRegular/CaseII/Statement.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/flt-regular/blob/69c70f28505f8431496e0cf4b158b97b1863cced/FltRegular/CaseII/Statement.lean#L22-L32

module
public import Definitions.hex_93.hex_57.Def_FltRegular_NumberTheory_RegularPrimes
public import Definitions.hex_ca.hex_7c.Def_FltRegular_CaseII_InductionStep
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Definitions.hex_6e.hex_53.Def_FltRegular_CaseII_Statement
set_option autoImplicit false
@[expose] public section
public section
open scoped nonZeroDivisors NumberField
open Polynomial
variable {K : Type} {p : ℕ} [hpri : Fact p.Prime] [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] (hp : p ≠ 2) [Fintype (ClassGroup (𝓞 K))]
  (hreg : p.Coprime <| Fintype.card <| ClassGroup (𝓞 K))
variable {ζ : K} (hζ : IsPrimitiveRoot ζ p)
open FltRegular
include hp hreg

theorem FltRegular.not_exists_solution {m : ℕ} (hm : 1 ≤ m) :
  ¬∃ (x' y' z' : 𝓞 K) (ε₃ : (𝓞 K)ˣ),
    ¬((hζ.toInteger : 𝓞 K) - 1 ∣ y') ∧ ¬((hζ.toInteger : 𝓞 K) - 1 ∣ z') ∧
    x' ^ p + y' ^ p = ε₃ * (((hζ.toInteger : 𝓞 K) - 1) ^ m * z') ^ p := by sorry
