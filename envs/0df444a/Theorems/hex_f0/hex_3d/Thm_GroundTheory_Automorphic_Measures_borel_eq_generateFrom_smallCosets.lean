-- Prove2me | Theorems.hex_f0.hex_3d.Thm_GroundTheory_Automorphic_Measures_borel_eq_generateFrom_smallCosets
-- name    : GroundTheory.Automorphic.Measures.borel_eq_generateFrom_smallCosets
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T10:08:07.130356+00:00
-- url     : https://prove2.me/theorems/f03de20c-4533-50c0-9788-4ea17be6d9a8
-- title:
--   Measures: borel eq generate From small Cosets
-- statement:
--   The Measures construction uses the borel eq generate From small Cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Measures.lean#L61-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Measures.lean#L61-L87

import Mathlib
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_1f.hex_3c.Def_GroundTheory_AutomorphicForms_MeasuresChart
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_92.hex_2e.Def_GroundTheory_AutomorphicForms_Measures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Measure Topology Filter Set ValuativeRel
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Measures
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (K : Subgroup G)
variable {K}

theorem GroundTheory.Automorphic.Measures.borel_eq_generateFrom_smallCosets
    (hN : ∀ U ∈ 𝓝 (1 : G), ∃ N : Subgroup G, IsSmallNormal K N ∧ (N : Set G) ⊆ U) :
    ‹MeasurableSpace G› = MeasurableSpace.generateFrom (smallCosets K) := by sorry
