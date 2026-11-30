-- Prove2me | Theorems.hex_e6.hex_0c.Thm_unit_inv_conj_is_root_of_unity
-- name    : unit_inv_conj_is_root_of_unity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T01:35:33.528066+00:00
-- url     : https://prove2.me/theorems/e60c56bb-8785-4485-a947-b3423777a778
-- title:
--   unit inv conj is root of unity: unit inv conj is root of unity
-- statement:
--   The unit inv conj is root of unity construction uses the unit inv conj is root of unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/flt-regular/blob/69c70f28505f8431496e0cf4b158b97b1863cced/FltRegular/NumberTheory/Cyclotomic/UnitLemmas.lean#L77-L100
-- source:
--   https://github.com/leanprover-community/flt-regular/blob/69c70f28505f8431496e0cf4b158b97b1863cced/FltRegular/NumberTheory/Cyclotomic/UnitLemmas.lean#L77-L100

module
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Definitions.hex_a0.hex_59.Def_FltRegular_NumberTheory_Cyclotomic_MoreLemmas
public import Definitions.hex_a4.hex_29.Def_FltRegular_NumberTheory_Cyclotomic_UnitLemmas
set_option autoImplicit false
@[expose] public section
public section
variable {p : ℕ} [NeZero p] {K : Type*} [Field K]
variable {ζ : K} (hζ : IsPrimitiveRoot ζ p)
open scoped nonZeroDivisors NumberField
open IsCyclotomicExtension NumberField Polynomial IsCMField
noncomputable section
local notation3 "η" => (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne p)).unit
set_option quotPrecheck false
local notation "I" => (Ideal.span ({(η - 1 : 𝓞 K)} : Set (𝓞 K)) : Ideal (𝓞 K))
variable [NumberField K] [IsCyclotomicExtension {p} ℚ K]

theorem unit_inv_conj_is_root_of_unity (u : (𝓞 K)ˣ) [H : Fact (p.Prime)] (hp : 2 < p) :
    haveI := IsCyclotomicExtension.Rat.isCMField (S := {p}) K ⟨p, rfl, hp⟩
    ∃ m : ℕ, u * (unitsComplexConj K u)⁻¹ = (η ^ m) ^ 2 := by sorry
