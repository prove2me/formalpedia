-- Prove2me | Theorems.hex_dd.hex_81.Thm_GlobalTheory_SW_DblAdm_admissible_of_sum_translates_quadraticCharacter
-- name    : GlobalTheory.SW.DblAdm.admissible_of_sum_translates_quadraticCharacter
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:26:49.958618+00:00
-- url     : https://prove2.me/theorems/dd819fea-a7d2-515a-b63c-be9696c3fea5
-- title:
--   Dbl Adm: admissible of sum translates quadratic Character
-- statement:
--   The Dbl Adm construction uses the admissible of sum translates quadratic Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AdmissibleDoubledHermitianThetaFamily.lean#L126-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AdmissibleDoubledHermitianThetaFamily.lean#L126-L255

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacterStatement
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_3c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleDoubledHermitianThetaFamily
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblAdm
variable {E : Type} [Field E] [NumberField E] {n r : ℕ}
variable [IsCMField E]

theorem GlobalTheory.SW.DblAdm.admissible_of_sum_translates_quadraticCharacter : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n r M : ℕ), 0 < M → ∀ K K₀ : Lt E r, K.FG → Submodule.span E (K : Set (Fin r → E)) = ⊤ → K₀.FG → ∀ (B β : Matrix (Fin r) (Fin r) E) (t : ℂ) (J : Type) [Fintype J] (a : J → J → ℂ) (P : J → Matrix (Fin n) (Fin r) E → Prop) (F : Fam E n r), (∀ h : Matrix (Fin n) (Fin n) E, (∃ s : ℕ, 0 < s ∧ s.Coprime M ∧ ∃ z : Matrix (Fin n) (Fin n) E, IntM z ∧ (s : E) • (h - 1) = (M : E) • z) → ∀ k y, P k y → P k (h * y)) → (∀ Λ ∈ Vset E n M, ∃ c : J → Matrix (Fin n) (Fin r) E, ∀ k, c k ∈ tens Λ K₀ ∧ P k (c k)) → (∀ Λ ∈ Vset E n M, ∀ c : J → Matrix (Fin n) (Fin r) E, (∀ k, c k ∈ tens Λ K₀ ∧ P k (c k)) → ∀ x, F Λ x = ∑ k, ∑ k', a k k' * heisH (c k - c k') ((c k + c k') * B) (fun x => if x ∈ tens Λ K then t * cexp (π * I * ((Algebra.trace ℚ E (x * β * ccT x).trace : ℚ) : ℂ)) else 0) x) → ∃ R, admitted M R F := by sorry
