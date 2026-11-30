-- Prove2me | Theorems.hex_e3.hex_62.Thm_GlobalTheory_DepletedValue_good_one
-- name    : GlobalTheory.DepletedValue.good_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T17:18:54.430232+00:00
-- url     : https://prove2.me/theorems/e3623fac-f83c-5bf2-99f6-15a93ec527f6
-- title:
--   Depleted Value: good one
-- statement:
--   The Depleted Value construction uses the good one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepletedEisensteinProductValueNeZeroOfRankin.lean#L178-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepletedEisensteinProductValueNeZeroOfRankin.lean#L178-L294

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_84.hex_3e.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_Chapter
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeVOperatorRaisesLevelStatement
import Definitions.hex_6b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqEqOfPosCoeffEqStatement
import Definitions.hex_2e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqHeckeUAndDepletionStatement
import Definitions.hex_32.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPeriodicWeightsIsModularFormStatement
import Definitions.hex_2b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEisensteinSeriesTwistedHeckeUHeckeVStatement
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeUVCauchyProductIdentitiesStatement
import Definitions.hex_68.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletCharFiniteFourierTransformPropertiesStatement
import Definitions.hex_9e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructureStatement
import Definitions.hex_17.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqMulAndQExpansionStatement
import Definitions.hex_f8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZsEqMulDepEisStatement
import Definitions.hex_aa.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedEisensteinProductValueNeZeroOfRankin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.DepletedValue

theorem GlobalTheory.DepletedValue.good_one (e N l : ℕ) (χ θ : DirichletCharacter ℂ N) (φ : DirichletCharacter ℂ (N * l))
    (α c₀ c₁ : ℂ) (B : ℕ) (c : ℕ → ℂ) (he : 1 ≤ e) (hN : 0 < N) (hl : l.Prime) (hlN : ¬ l ∣ N) (hα0 : α ≠ 0)
    (hU : ∀ a, MF (2 * e + 1) (N * l) (ch χ⁻¹) a → lam B c (Uo l a) = α * lam B c a)
    (hθ : θ (-1) = (-1) ^ e * (1 : DirichletCharacter ℂ l) (-1)) (hχ : χ (-1) = -1) (hθχ : θ * χ ≠ 1)
    (hφ : ∀ d : ℤ, ch φ d = ch (θ * χ) d * ch (1 : DirichletCharacter ℂ l) d)
    (hF : MF e (N * l) (fun d => ch (1 : DirichletCharacter ℂ l) d * ch θ d) (eis e c₀ (ch (1 : DirichletCharacter ℂ l)) (ch θ)))
    (hE : MF (e + 1) (N * l) (ch φ⁻¹) (eis (e + 1) c₁ (hat φ) fun _ => 1))
    (hlam : lam B c (mul (eis e c₀ (ch (1 : DirichletCharacter ℂ l)) (ch θ)) (eis (e + 1) c₁ (hat φ) fun _ => 1)) ≠ 0)
    (hαχ : α ≠ (l : ℂ) ^ e * χ⁻¹ l) :
    ∃ c' : ℂ, MF (2 * e + 1) (N * l) (ch χ⁻¹) (mul (eis e c₀ (ch (1 : DirichletCharacter ℂ l)) (ch θ))
        (eis (e + 1) c' (fun y => ch (1 : DirichletCharacter ℂ l)⁻¹ y * hat ⇑(θ * χ) y) fun _ => 1)) ∧
      lam B c (mul (eis e c₀ (ch (1 : DirichletCharacter ℂ l)) (ch θ))
        (eis (e + 1) c' (fun y => ch (1 : DirichletCharacter ℂ l)⁻¹ y * hat ⇑(θ * χ) y) fun _ => 1)) ≠ 0 := by sorry
