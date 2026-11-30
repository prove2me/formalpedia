-- Prove2me | Theorems.hex_ec.hex_b9.Thm_GlobalTheory_Hk_pet_heckeT_adj
-- name    : GlobalTheory.Hk.pet_heckeT_adj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:04:45.235104+00:00
-- url     : https://prove2.me/theorems/ecb987cb-420f-5e2e-a3ab-89c2ecee6132
-- title:
--   Hk: pet hecke T adj
-- statement:
--   The Hk construction uses the pet hecke T adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PeterssonCosetIntegralSumHeckeTAdjoint.lean#L288-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PeterssonCosetIntegralSumHeckeTAdjoint.lean#L288-L358

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCuspFormGamma1InterGamma0Statement
import Definitions.hex_dd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspFormStatement
import Definitions.hex_9e.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_PetAdjQuot
import Definitions.hex_c4.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumHeckeTAdjoint
import Theorems.hex_5a.hex_3d.Thm_UpperTheory_V_Lit_KT_quotInt_tower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold ComplexConjugate
open GlobalTheory GlobalTheory.Hk
open UpperTheory.V.Lit.KT (quotInt quotInt_tower)
open PetAdjT

theorem GlobalTheory.Hk.pet_heckeT_adj : ∀ (N l q : ℕ) (k : ℤ) (σ σ' : SL(2, ℤ)), 0 < N → 0 < l → q.Prime → ¬ q ∣ N * l →
    IsDia N l q σ → IsDia N l q σ' → ∀ f g : CuspForm (lev N l) k,
    pet (lev N l) k (heckeT k q σ ⇑f) (dia k σ' ⇑g) = pet (lev N l) k ⇑f (heckeT k q σ ⇑g) := by sorry
