-- Prove2me | Theorems.hex_f9.hex_66.Thm_GroundTheory_Automorphic_GodementSection_vecMul_zero_cons_mem_subring_iff
-- name    : GroundTheory.Automorphic.GodementSection.vecMul_zero_cons_mem_subring_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:24:31.374188+00:00
-- url     : https://prove2.me/theorems/f966237e-cb09-51d5-808e-87e4fdfdb964
-- title:
--   Godement Section: vec Mul zero cons mem subring iff
-- statement:
--   The Godement Section construction uses the vec Mul zero cons mem subring iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L543-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L543-L563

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

theorem GroundTheory.Automorphic.GodementSection.vecMul_zero_cons_mem_subring_iff {R : Type*} [CommRing R] (O : Subring R)
    {k : GL (Fin 2) R} (hk : ∀ i j, (k : Matrix (Fin 2) (Fin 2) R) i j ∈ O)
    (hk' : ∀ i j, ((k⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j ∈ O) (t : R) :
    (∀ j, (![0, t] ᵥ* (k : Matrix (Fin 2) (Fin 2) R)) j ∈ O) ↔ t ∈ O := by sorry
