-- Prove2me | Theorems.hex_f4.hex_e1.Thm_UnitaryProducts_PaperProof_hamiltonianEnergy_pi_bound
-- name    : UnitaryProducts.PaperProof.hamiltonianEnergy_pi_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:25.691159+00:00
-- url     : https://prove2.me/theorems/f4e15cf5-5631-58df-b667-e449bc4e1f20
-- title:
--   Paper Proof: hamiltonian Energy pi bound
-- statement:
--   The width-pi display in Appendix B: `𝓔_π(H)` is bounded by the three decimal
--   coefficients of Theorem A. Bound the endpoint norms, then each coefficient.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesPi.lean#L74-L108
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesPi.lean#L74-L108

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set Real
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.hamiltonianEnergy_pi_bound (H Hd : ℝ → 𝕄)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L : ℝ} (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ L * |t - s|) :
    hamiltonianEnergy π L H ≤ (116 / 1000 : ℝ) * unitSupNorm Hd +
      (143 / 1000 : ℝ) * L + (61 / 1000 : ℝ) * unitSupNorm Hd ^ 2 := by sorry
