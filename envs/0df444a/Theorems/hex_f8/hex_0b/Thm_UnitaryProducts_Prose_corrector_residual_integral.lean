-- Prove2me | Theorems.hex_f8.hex_0b.Thm_UnitaryProducts_Prose_corrector_residual_integral
-- name    : UnitaryProducts.Prose.corrector_residual_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:08:15.670167+00:00
-- url     : https://prove2.me/theorems/f80ba3e1-b32d-5253-ad2d-31a8120b5678
-- title:
--   Prose: corrector residual integral
-- statement:
--   Substitution of the corrector equation leaves the integral of the change
--   in the derivative and the product of the Hamiltonian difference with the correction.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/SyncSteps.lean#L62-L69
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/SyncSteps.lean#L62-L69

module
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.corrector_residual_integral {K Kd : ℝ → 𝕄} {τ : ℝ} (Y Yd : 𝕄)
    (hd : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt K (Kd s) s)
    (hi : IntervalIntegrable Kd volume 0 τ)
    (heq : Yd + I • (K 0 * Y - Y * K 0) = τ • Kd 0) :
    K τ - K 0 - Yd - I • (K τ * Y - Y * K 0) =
      (∫ s in (0 : ℝ)..τ, Kd s - Kd 0) - I • ((K τ - K 0) * Y) := by sorry
