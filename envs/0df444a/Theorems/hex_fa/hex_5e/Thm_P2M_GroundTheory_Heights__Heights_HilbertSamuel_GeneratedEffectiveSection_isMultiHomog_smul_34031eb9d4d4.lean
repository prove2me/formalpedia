-- Prove2me | Theorems.hex_fa.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_isMultiHomog_smul_34031eb9d4d4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_isMultiHomog_smul_34031eb9d4d4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:21:42.550917+00:00
-- url     : https://prove2.me/theorems/fa5e7078-1e86-52e9-a4a5-f30c2907c655
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section is Multi Homog smul 34031eb9d4d4: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section is Multi
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section is Multi Homog smul 34031eb9d4d4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section is Multi Homog smul 34031eb9d4d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean#L34-L36

import Mathlib
import Definitions.hex_71.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedEffectiveSection
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_96.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_DivCycleEqZeroOfFormNotMem
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_d9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedEffectiveSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_isMultiHomog_smul_34031eb9d4d4 {p : MRingOver F ι} {a : K → ℕ} (r : F) (hp : IsMultiHomog p a) :
    IsMultiHomog (r • p) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedEffectiveSection».«isMultiHomog_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_isMultiHomog_smul_34031eb9d4d4
