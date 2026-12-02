-- Prove2me | Theorems.hex_f1.hex_99.Thm_UnitaryProducts_neg_mulR_pow_apply
-- name    : UnitaryProducts.neg_mulR_pow_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:14:20.474548+00:00
-- url     : https://prove2.me/theorems/f1999b5f-f2ae-5f11-b42f-a76f4e0089c0
-- title:
--   Unitary Products: neg mul R pow apply
-- statement:
--   The Unitary Products construction uses the neg mul R pow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L122-L130
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L122-L130

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.neg_mulR_pow_apply (X : 𝕄) (n : ℕ) :
    ∀ E : 𝕄, ((-(mulR X)) ^ n) E = (-1 : ℂ) ^ n • (E * X ^ n) := by sorry
