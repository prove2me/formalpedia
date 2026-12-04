-- Prove2me | Theorems.hex_e6.hex_5c.Thm_GlobalTheory_CompanionTheory_OrbitCount_mem_map_dg
-- name    : GlobalTheory.CompanionTheory.OrbitCount.mem_map_dg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:43:43.683962+00:00
-- url     : https://prove2.me/theorems/e65ccdae-e1f0-5a23-beac-f79744856b2c
-- title:
--   Orbit Count: mem map dg
-- statement:
--   The Orbit Count construction uses the mem map dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L106-L111

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]

theorem GlobalTheory.CompanionTheory.OrbitCount.mem_map_dg {Z : Subgroup H} {g : H × H} : g ∈ Z.map dg ↔ g.1 = g.2 ∧ g.1 ∈ Z := by sorry
