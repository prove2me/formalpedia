-- Prove2me | Theorems.hex_e0.hex_7a.Thm_GlobalTheory_UCls_Det_smul_mem_hat
-- name    : GlobalTheory.UCls.Det.smul_mem_hat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:49:12.473878+00:00
-- url     : https://prove2.me/theorems/e07a673b-b085-40b5-ab00-e71f7edfa51c
-- title:
--   Det: smul mem hat
-- statement:
--   The Det construction uses the smul mem hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisAutMemAdelicCompletionIntegral.lean#L203-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisAutMemAdelicCompletionIntegral.lean#L203-L221

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
import Theorems.hex_4b.hex_98.Thm_GlobalTheory_AdLat_Scale_smul_mem_hat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.UCls.Det.smul_mem_hat (Λ : Submodule (𝓞 E) (Fin n → E)) {a : RA F E} {z : Fin n → RA F E}
    (ha : a ∈ hat1 F {x : E | IsIntegral ℤ x}) (hz : z ∈ hat F (Λ : Set (Fin n → E))) :
    a • z ∈ hat F (Λ : Set (Fin n → E)) := by sorry
