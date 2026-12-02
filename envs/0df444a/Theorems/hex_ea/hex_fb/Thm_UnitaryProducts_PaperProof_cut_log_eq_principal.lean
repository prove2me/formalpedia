-- Prove2me | Theorems.hex_ea.hex_fb.Thm_UnitaryProducts_PaperProof_cut_log_eq_principal
-- name    : UnitaryProducts.PaperProof.cut_log_eq_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:22:24.940153+00:00
-- url     : https://prove2.me/theorems/eafb5ff0-e0c6-57a0-8833-8264d6628e74
-- title:
--   Paper Proof: cut log eq principal
-- statement:
--   Centering an open spectral turn places the unitary spectrum in the slit
--   plane and recovers its Hermitian logarithm by continuous functional calculus.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrincipalLog.lean#L34-L58
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrincipalLog.lean#L34-L58

module
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000

theorem UnitaryProducts.PaperProof.cut_log_eq_principal {G W : 𝕄} {α : ℝ} (hG : G.IsHermitian)
    (he : evol G 1 = W)
    (hopen : ∀ x ∈ spectrum ℝ G, x ∈ Ioo α (α + 2 * π)) :
    spectrum ℂ (Complex.exp (I * ((α + π : ℝ) : ℂ)) • W) ⊆ Complex.slitPlane ∧
      G = ((α + π : ℝ) : ℂ) • 1 +
        I • cfc Complex.log (Complex.exp (I * ((α + π : ℝ) : ℂ)) • W) := by sorry
