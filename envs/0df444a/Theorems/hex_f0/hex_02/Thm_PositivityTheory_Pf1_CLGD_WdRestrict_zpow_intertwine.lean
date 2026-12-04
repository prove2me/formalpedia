-- Prove2me | Theorems.hex_f0.hex_02.Thm_PositivityTheory_Pf1_CLGD_WdRestrict_zpow_intertwine
-- name    : PositivityTheory.Pf1.CLGD.WdRestrict.zpow_intertwine
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:42:46.995484+00:00
-- url     : https://prove2.me/theorems/f00276fa-8e82-58f7-afb2-42383137d3d4
-- title:
--   Wd Restrict: zpow intertwine
-- statement:
--   The Wd Restrict construction uses the zpow intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/WdRestrict.lean#L312-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/WdRestrict.lean#L312-L331

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_16.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_WdRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open scoped Pointwise Topology
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.WdRestrict

theorem PositivityTheory.Pf1.CLGD.WdRestrict.zpow_intertwine {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂]
    [Module R M₂] (T : M₁ →ₗ[R] M₂) (u : (End R M₁)ˣ) (u' : (End R M₂)ˣ)
    (hu : ∀ x, (u' : End R M₂) (T x) = T ((u : End R M₁) x)) (n : ℤ) (x : M₁) :
    ((u' ^ n : (End R M₂)ˣ) : End R M₂) (T x) = T (((u ^ n : (End R M₁)ˣ) : End R M₁) x) := by sorry
