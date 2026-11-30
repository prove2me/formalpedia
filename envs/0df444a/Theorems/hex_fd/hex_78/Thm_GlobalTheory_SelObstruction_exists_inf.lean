-- Prove2me | Theorems.hex_fd.hex_78.Thm_GlobalTheory_SelObstruction_exists_inf
-- name    : GlobalTheory.SelObstruction.exists_inf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:49:19.389023+00:00
-- url     : https://prove2.me/theorems/fd78d278-75d8-503c-80cf-c5abd677757d
-- title:
--   Sel Obstruction: exists inf
-- statement:
--   The Sel Obstruction construction uses the exists inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerObstructionLeResidualSelmerSimpleExtension.lean#L356-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerObstructionLeResidualSelmerSimpleExtension.lean#L356-L363

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLCoeffMapFunctorial
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLSaturatedOfSelmerSetup
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepOnEqOfEqOne
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalEulerChar
import Definitions.hex_82.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptySubquotEquiv
import Definitions.hex_37.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0TwDualEqZero
import Definitions.hex_03.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelAllLeInf
import Definitions.hex_bd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfComm
import Definitions.hex_52.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDegreeSum
import Definitions.hex_79.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerObstructionLeResidualSelmerSimpleExtension
import Theorems.hex_d0.hex_1b.Thm_ReciprocityTheory_Gal_continuous_toGS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelObstruction
open GlobalTheory.SelLeftExact
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  (l : ℕ) {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] [TopologicalSpace M] [DiscreteTopology M]
variable {S : Finset (HeightOneSpectrum (𝓞 F))} (A : Formalism.GaloisCohomology.Places F Ω) {Sig : Set (HeightOneSpectrum (𝓞 F))}
  (hS : ∀ v, v ∈ S ↔ ((l : ℕ) : 𝓞 F) ∈ v.asIdeal ∨ v ∈ Sig)
  (ρ : Representation Λ (GS Ω (S : Set (HeightOneSpectrum (𝓞 F)))) M)
  (L : ∀ v, Submodule Λ (H1 ((ρ.comp (toGS Ω _)).comp (Dec (F := F) (A.1 v)).subtype)))
include hS

theorem GlobalTheory.SelObstruction.exists_inf (hc : ContAction ρ) (x : H1 (ρ.comp (toGS Ω _)))
    (hx : x ∈ Formalism.GaloisCohomology.SelAll (ρ.comp (toGS Ω _)) A (Formalism.GaloisCohomology.bkCond (ρ.comp (toGS Ω _)) A l Sig L)) :
    ∃ y : Sel ρ (locAb l S A) (continuous_locAb l S A) fun v => L v.1,
      resH1 ρ (toGS Ω _) (continuous_toGS Ω _) y.1 = x := by sorry
