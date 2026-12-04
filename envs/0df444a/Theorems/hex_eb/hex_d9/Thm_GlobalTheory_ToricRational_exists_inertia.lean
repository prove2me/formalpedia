-- Prove2me | Theorems.hex_eb.hex_d9.Thm_GlobalTheory_ToricRational_exists_inertia
-- name    : GlobalTheory.ToricRational.exists_inertia
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:42:53.543037+00:00
-- url     : https://prove2.me/theorems/ebd9c3e8-2dab-5aa2-ad4c-ad44b2c957aa
-- title:
--   Toric Rational: exists inertia
-- statement:
--   The Toric Rational construction uses the exists inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValApplySubLtOne.lean#L140-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValApplySubLtOne.lean#L140-L235

import Mathlib
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_b4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubringIntegralClosureCompleteDVR
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_6f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValApplySubLtOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual GlobalTheory.CMVal GlobalTheory.HeckeGal IsLocalRing
open GlobalTheory GlobalTheory.ToricRational
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
variable {O}

theorem GlobalTheory.ToricRational.exists_inertia (hk : IsAlgClosed (ResidueField O)) {l : ℕ} (hl : l ≠ 0) (hO : (l : O) ∈ maximalIdeal O)
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (J : Ω →+* AlgebraicClosure (FractionRing O))
    (hJ : ∀ x : K, J (algebraMap K Ω x) ∈ (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))).range) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (A : ValuationSubring Ω), (l : 𝓞 K) ∈ v.asIdeal ∧ IsPlaceOver A v ∧
      ∀ τ : AlgebraicClosure (FractionRing O) ≃ₐ[FractionRing O] AlgebraicClosure (FractionRing O),
        ∃ g : G K Ω, g ∈ Ine (F := K) A ∧ ∀ x, J (g x) = τ (J x) := by sorry
