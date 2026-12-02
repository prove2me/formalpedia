-- Prove2me | Theorems.hex_f4.hex_1c.Thm_UnitaryProducts_PaperProof_conjugation_sub_eq_commutator_integral
-- name    : UnitaryProducts.PaperProof.conjugation_sub_eq_commutator_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:20:53.998166+00:00
-- url     : https://prove2.me/theorems/f41cca28-a44d-53c9-8f58-f00ccc1f3791
-- title:
--   Paper Proof: conjugation sub eq commutator integral
-- statement:
--   Integrating the verified derivative of conjugation gives the endpoint
--   identity used in the third line of Lemma A.3's derivation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L134-L144
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L134-L144

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.conjugation_sub_eq_commutator_integral (Ω D : 𝕄) (τ : ℝ) :
    evol Ω (-τ) * D * evol Ω τ - D = I • adL Ω (centeredPrimitive Ω D τ) := by sorry
