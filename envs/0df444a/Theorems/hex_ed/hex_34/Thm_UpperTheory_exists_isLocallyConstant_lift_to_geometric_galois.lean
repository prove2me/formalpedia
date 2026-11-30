-- Prove2me | Theorems.hex_ed.hex_34.Thm_UpperTheory_exists_isLocallyConstant_lift_to_geometric_galois
-- name    : UpperTheory.exists_isLocallyConstant_lift_to_geometric_galois
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:31:21.535163+00:00
-- url     : https://prove2.me/theorems/ed344780-f028-4202-969e-257fc5689220
-- title:
--   Upper Theory: exists is Locally Constant lift to geometric galois
-- statement:
--   The Upper Theory construction uses the exists is Locally Constant lift to geometric galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/ExistsIsLocallyConstantLiftToGeometricGalois.lean#L5-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/ExistsIsLocallyConstantLiftToGeometricGalois.lean#L5-L57

import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_f8.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_ExistsIsLocallyConstantLiftToGeometricGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K4

theorem UpperTheory.exists_isLocallyConstant_lift_to_geometric_galois :
    ∀ {F K Kb Z : Type} [Field F] [Field K] [Field Kb] [Algebra F K] [Algebra F Kb] [Algebra K Kb] [IsScalarTower F K Kb] [Algebra.IsAlgebraic F Kb] [Zero Z] (η₀ : (Kb ≃ₐ[K] Kb) → Z), IsLocallyConstant η₀ → ∃ η : (Kb ≃ₐ[F] Kb) → Z, IsLocallyConstant (fun g : geo F K Kb => η g) ∧ ∀ (g : Kb ≃ₐ[F] Kb) (g' : Kb ≃ₐ[K] Kb), g ∈ geo F K Kb → (∀ z, g' z = g z) → η g = η₀ g' := by sorry
