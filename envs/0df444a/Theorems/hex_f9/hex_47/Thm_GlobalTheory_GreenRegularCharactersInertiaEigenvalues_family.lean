-- Prove2me | Theorems.hex_f9.hex_47.Thm_GlobalTheory_GreenRegularCharactersInertiaEigenvalues_family
-- name    : GlobalTheory.GreenRegularCharactersInertiaEigenvalues.family
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:58:40.463478+00:00
-- url     : https://prove2.me/theorems/f947f178-38e2-5a5c-9de4-99363de15538
-- title:
--   Green Regular Characters Inertia Eigenvalues: family
-- statement:
--   The Green Regular Characters Inertia Eigenvalues construction uses the family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GreenCuspidalCharsByRegularCharsProof.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GreenCuspidalCharsByRegularCharsProof.lean#L23-L33

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalCharacterOfRegularCharacterGLnStatement
import Definitions.hex_11.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonicIrreducibleInjectRegularCharacterOrbitsStatement
import Definitions.hex_68.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCuspidalMultisetsTotalDegreeLeStatement
import Definitions.hex_0c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardMonicNatDegreeCoeffZeroNeZeroStatement
import Definitions.hex_cd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GreenCuspidalCharsByRegularCharsProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GreenRegularCharactersInertiaEigenvalues
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GreenRegularCharactersInertiaEigenvalues.family (g : ℕ) [Fact g.Prime] (e : ℕ) (he : 0 < e) (K : Type) [Field K] [Algebra (ZMod g) K]
    (hK : Module.finrank (ZMod g) K = e) (τ : (Kˣ →* ℂˣ) → Gn g e → ℂ)
    (h1 : ∀ θ, IsRegularChar g e θ → IsCusp (τ θ))
    (h2 : ∀ θ θ', IsRegularChar g e θ → IsRegularChar g e θ' → (τ θ = τ θ' ↔ ∃ i < e, θ' = θ ^ g ^ i)) :
    ∃ L : (ZMod g)[X] → Gn g e → ℂ,
      (∀ P, IsPrimeLab e P → IsCusp (L P) ∧ ∃ θ, IsRegularChar g e θ ∧ L P = τ θ) ∧
      ∀ P P', IsPrimeLab e P → IsPrimeLab e P' → L P = L P' → P = P' := by sorry
