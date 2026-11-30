-- Prove2me | Theorems.hex_e7.hex_c3.Thm_GroundTheory_Automorphic_GodementSection_conductor_mul_inv_primes
-- name    : GroundTheory.Automorphic.GodementSection.conductor_mul_inv_primes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:24:29.466238+00:00
-- url     : https://prove2.me/theorems/e7c38e60-1aa4-4786-b9fe-8b23c835d0c7
-- title:
--   Godement Section: conductor mul inv primes
-- statement:
--   The Godement Section construction uses the conductor mul inv primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L731-L743
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L731-L743

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GodementSection.conductor_mul_inv_primes (χ₁ χ₂ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hχ₁ : ∀ v, v.asIdeal ∣ χ₁.conductor → v ∈ S) (hχ₂ : ∀ v, v.asIdeal ∣ χ₂.conductor → v ∈ S)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal ∣ (χ₁ * χ₂⁻¹).conductor) : v ∈ S := by sorry
