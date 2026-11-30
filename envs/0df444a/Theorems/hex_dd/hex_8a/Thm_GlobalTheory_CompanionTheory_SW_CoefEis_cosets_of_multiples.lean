-- Prove2me | Theorems.hex_dd.hex_8a.Thm_GlobalTheory_CompanionTheory_SW_CoefEis_cosets_of_multiples
-- name    : GlobalTheory.CompanionTheory.SW.CoefEis.cosets_of_multiples
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:28:34.908971+00:00
-- url     : https://prove2.me/theorems/dd8abcdc-434e-52f0-a5f5-bdeb35b71970
-- title:
--   Coef Eis: cosets of multiples
-- statement:
--   The Coef Eis construction uses the cosets of multiples property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SchurFunctionSmoothRightInvariant.lean#L113-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SchurFunctionSmoothRightInvariant.lean#L113-L151

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_4d.hex_a2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionGrowthBoundStatement
import Definitions.hex_c9.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeFundamentalDomainVolumeStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_1e.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionSmoothRightInvariant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.CoefEis

theorem GlobalTheory.CompanionTheory.SW.CoefEis.cosets_of_multiples : ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 0 < N → ∀ H : AddSubgroup F, (∀ b, b ∈ H ↔ ∃ r : 𝓞 F, b = (N : F) * (r : F)) → (∀ y : A F, ∃ q : F ⧸ H, y - algebraMap F (A F) q.out ∈ {x : A F | ∃ z ∈ Oh F, x = (N : A F) * z}) ∧ ∀ q q' : F ⧸ H, (∃ w ∈ {x : A F | ∃ z ∈ Oh F, x = (N : A F) * z}, ∃ w' ∈ {x : A F | ∃ z ∈ Oh F, x = (N : A F) * z}, algebraMap F (A F) q.out + w = algebraMap F (A F) q'.out + w') → q = q' := by sorry
