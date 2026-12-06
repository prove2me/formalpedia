-- Prove2me | Theorems.hex_db.hex_dd.Thm_GlobalTheory_T_character_tameQuotient_jointPowers_tameGenerator
-- name    : GlobalTheory.T.character_tameQuotient_jointPowers_tameGenerator
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:27:50.287146+00:00
-- url     : https://prove2.me/theorems/dbdd7079-8e7a-5126-bcc6-b754b12cc85c
-- title:
--   T: character tame Quotient joint Powers tame Generator
-- statement:
--   The T construction uses the character tame Quotient joint Powers tame Generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharacterTameQuotientJointPowersTameGeneratorStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharacterTameQuotientJointPowersTameGeneratorStatement.lean#L10-L11

import Mathlib
import Definitions.hex_88.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterTameQuotientJointPowersTameGenerator
import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_80.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootEqOfClose
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterTameQuotientJointPowersTameGeneratorStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.character_tameQuotient_jointPowers_tameGenerator : ∀ {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (γ : G E Ω), TameGenAt A γ → ∀ {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [TopologicalSpace O] [IsTopologicalRing O], IsAdic (IsLocalRing.maximalIdeal O) → ∀ (χ : G E Ω →* Oˣ), Continuous (fun g => ((χ g : Oˣ) : O)) → ∀ (m : ℕ), 0 < m → ¬ A.valuation (m : Ω) < 1 → (∀ σ ∈ Ine (F := E) A, χ σ ^ m = 1) → ∀ (e : E) (π : Ω), π ≠ 0 → π ^ m = algebraMap E Ω e → ∀ σ ∈ Ine (F := E) A, ∃ n : ℕ, χ σ = χ γ ^ n ∧ σ π / π = (γ π / π) ^ n := by sorry
