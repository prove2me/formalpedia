-- Prove2me | Theorems.hex_ea.hex_ce.Thm_UnitaryProducts_PaperProof_crossing_projectors_extend
-- name    : UnitaryProducts.PaperProof.crossing_projectors_extend
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:40.943154+00:00
-- url     : https://prove2.me/theorems/eace3b55-a9e2-5930-9577-bdaa88af2741
-- title:
--   Paper Proof: crossing projectors extend
-- statement:
--   A continuous family that is a spectral projector away from one crossing
--   is an orthogonal projector commuting with the Hamiltonian at the crossing too.
--   In particular this justifies both endpoint commutations in Example 5.3.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean#L105-L131
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean#L105-L131

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_b2.hex_62.Def_UnitaryProducts_PaperProof_Crossings
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Set Real Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.crossing_projectors_extend (H P : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hcH : ContinuousOn H (Icc (0 : ℝ) 1))
    (hcP : ContinuousOn P (Icc (0 : ℝ) 1)) (s₀ : ℝ)
    (hP : ∀ s, ∀ hs : s ∈ Icc (0 : ℝ) 1, s ≠ s₀ →
      ∃ μ : ℝ, P s = specProj (hH s hs) {μ}) :
    ∀ s ∈ Icc (0 : ℝ) 1, IsStarProjection (P s) ∧ Commute (P s) (H s) := by sorry
