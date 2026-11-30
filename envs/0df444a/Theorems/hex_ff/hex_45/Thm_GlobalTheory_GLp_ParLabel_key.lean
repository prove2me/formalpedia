-- Prove2me | Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
-- name    : GlobalTheory.GLp.ParLabel.key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:33:06.444594+00:00
-- url     : https://prove2.me/theorems/ff451f58-b54b-5035-a4ea-339946ecbd17
-- title:
--   Par Label: key
-- statement:
--   The Par Label construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelOfParabolicVector.lean#L85-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelOfParabolicVector.lean#L85-L125

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_b4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEqStatement
import Definitions.hex_08.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegreeStatement
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocityStatement
import Definitions.hex_cc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionActionOnFixK1
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelMulOfConstituentStatement
import Definitions.hex_55.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelOfParabolicVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.ParLabel
variable {G : Type} [Group G] [Fintype G]
variable {A : Type} [Group A] [Fintype A]
variable {B : Type} [Group B] [Fintype B]

theorem GlobalTheory.GLp.ParLabel.key (i : A →* G) (j : B →* G) (hc : ∀ x y, Commute (i x) (j y)) (U : Subgroup G)
    (hi : ∀ x, ∀ u ∈ U, i x * u * (i x)⁻¹ ∈ U) (hj : ∀ x, ∀ u ∈ U, j x * u * (j x)⁻¹ ∈ U)
    (α : A → ℂ) (β : B → ℂ) (ψ : G → ℂ) (hα : IsIrr α) (hβ : IsIrr β) (hψ : IsIrr ψ)
    (hne : zOf ψ * (push i (zOf α) * (push j (zOf β) * mean U)) ≠ 0) :
    ∑ p : A × B, (∑ u : U, ψ (i p.1 * j p.2 * u)) * (α p.1⁻¹ * β p.2⁻¹) ≠ 0 := by sorry
