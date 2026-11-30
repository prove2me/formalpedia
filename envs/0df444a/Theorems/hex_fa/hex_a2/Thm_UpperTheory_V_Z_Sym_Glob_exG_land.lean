-- Prove2me | Theorems.hex_fa.hex_a2.Thm_UpperTheory_V_Z_Sym_Glob_exG_land
-- name    : UpperTheory.V.Z.Sym.Glob.exG_land
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:22:00.85619+00:00
-- url     : https://prove2.me/theorems/faa2740e-ea79-545c-8267-098970470dad
-- title:
--   Glob: ex G land
-- statement:
--   The Glob construction uses the ex G land property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/ExGLand.lean#L59-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/ExGLand.lean#L59-L129

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_72.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandherrAndLandherrSt
import Definitions.hex_4d.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_ExGLand
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.V.Z.Sym.Glob.exG_land {Δ : F} (hΔ : ∀ σ : F →+* ℝ, σ Δ < 0) (g : Fin 3 → F) (hg : ∀ i, TPos (g i)) (y : Lsq F Δ)
    (hy : algebraMap F (Lsq F Δ) (∏ i, g i) = y * star y) :
    ∃ P : Matrix (Fin 3) (Fin 3) (Lsq F Δ), IsUnit P.det ∧
      diagonal (fun i => algebraMap F (Lsq F Δ) (g i)) = Pᵀ * P.map star := by sorry
