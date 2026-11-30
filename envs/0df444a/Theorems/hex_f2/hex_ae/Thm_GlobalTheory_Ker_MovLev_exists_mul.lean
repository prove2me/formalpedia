-- Prove2me | Theorems.hex_f2.hex_ae.Thm_GlobalTheory_Ker_MovLev_exists_mul
-- name    : GlobalTheory.Ker.MovLev.exists_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:35:04.064595+00:00
-- url     : https://prove2.me/theorems/f2ae33a0-2d3b-5ec3-a688-df2a869260e5
-- title:
--   Mov Lev: exists mul
-- statement:
--   The Mov Lev construction uses the exists mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticesAtLevel.lean#L128-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticesAtLevel.lean#L128-L153

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCommonSmulMem
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.MovLev
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.AdLat.Translate
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (Af singleV)
open scoped TensorProduct Matrix Classical
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [Algebra F E] {n : ℕ}
variable [NumberField E]

theorem GlobalTheory.Ker.MovLev.exists_mul (P : Submonoid (𝓞 F)) (I : Ideal (𝓞 F))
    (hP : ∀ v : HeightOneSpectrum (𝓞 F), ¬ I ≤ v.asIdeal → ∃ s ∈ P, s ∈ v.asIdeal)
    {L Λ : Submodule (𝓞 E) (Fin n → E)} (hL : L.FG) (hΛ : Λ.FG) (hs : Submodule.span E (Λ : Set (Fin n → E)) = ⊤)
    (h : ∀ z ∈ hat F (L : Set (Fin n → E)), algebraMap (Af F) (RA F E) (idem I) • z ∈ hat F (Λ : Set (Fin n → E))) :
    ∃ s ∈ P, ∀ v ∈ L, algebraMap (𝓞 F) (𝓞 E) s • v ∈ Λ := by sorry
