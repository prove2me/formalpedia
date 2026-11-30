-- Prove2me | Theorems.hex_dc.hex_48.Thm_GlobalTheory_CompanionTheory_SW_CoefEis_unfold_char
-- name    : GlobalTheory.CompanionTheory.SW.CoefEis.unfold_char
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:28:44.976135+00:00
-- url     : https://prove2.me/theorems/dc4810ca-5906-51d8-904e-b8525afbdec1
-- title:
--   Coef Eis: unfold char
-- statement:
--   The Coef Eis construction uses the unfold char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SchurFunctionSmoothRightInvariant.lean#L59-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SchurFunctionSmoothRightInvariant.lean#L59-L82

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_4d.hex_a2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionGrowthBoundStatement
import Definitions.hex_c9.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeFundamentalDomainVolumeStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_1e.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionSmoothRightInvariant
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

theorem GlobalTheory.CompanionTheory.SW.CoefEis.unfold_char : ∀ (κ : Type) [Fintype κ] (Λ : AddSubgroup (κ → ℝ)) [Countable Λ] (D : Set (κ → ℝ)), IsAddFundamentalDomain Λ D volume → ∀ (c e : (κ → ℝ) → ℂ), Integrable c → Continuous e → (∀ x, ‖e x‖ = 1) → (∀ x y, e (x + y) = e x * e y) → (∀ l ∈ Λ, e l = 1) → ∀ s : κ → ℝ, ∑' l : Λ, ∫ x in D, c (x + (s + (l : κ → ℝ))) * e x = e (-s) * ∫ x, c x * e x := by sorry
