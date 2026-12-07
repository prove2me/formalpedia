-- Prove2me | Theorems.hex_e9.hex_3f.Thm_PositivityTheory_SiegelWeilFormula_Densx_mul_mem_nnRealSet
-- name    : PositivityTheory.SiegelWeilFormula.Densx.mul_mem_nnRealSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:23:23.502912+00:00
-- url     : https://prove2.me/theorems/e93f2cd3-6921-55f5-a253-cbbd090db6f9
-- title:
--   Densx: mul mem nn Real Set
-- statement:
--   The Densx construction uses the mul mem nn Real Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelDensities/TprodMemNnRealSet.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelDensities/TprodMemNnRealSet.lean#L14-L20

import Definitions.hex_a1.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_SWMeasCAll
import Definitions.hex_8e.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_TprodMemNnRealSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Densx
open NumberField IsDedekindDomain Topology Filter

theorem PositivityTheory.SiegelWeilFormula.Densx.mul_mem_nnRealSet {a b : ℂ} (ha : a ∈ nnRealSet) (hb : b ∈ nnRealSet) : a * b ∈ nnRealSet := by sorry
