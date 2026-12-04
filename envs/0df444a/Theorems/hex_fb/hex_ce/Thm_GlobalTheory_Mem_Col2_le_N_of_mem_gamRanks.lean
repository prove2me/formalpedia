-- Prove2me | Theorems.hex_fb.hex_ce.Thm_GlobalTheory_Mem_Col2_le_N_of_mem_gamRanks
-- name    : GlobalTheory.Mem.Col2.le_N_of_mem_gamRanks
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:34:15.981114+00:00
-- url     : https://prove2.me/theorems/fbcec33c-417a-5c6f-b507-c54a27a67008
-- title:
--   Col2: le N of mem gam Ranks
-- statement:
--   The Col2 construction uses the le N of mem gam Ranks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DGamDvdOfMinkMult.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DGamDvdOfMinkMult.lean#L13-L27

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeToLevelOfDvdTrueDGam
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_f3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DGamDvdOfMinkMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField Formalism.BasicNotions Formalism.L2.Col

theorem GlobalTheory.Mem.Col2.le_N_of_mem_gamRanks (R : Ranks) {n : ℕ} (hn : n ∈ gamRanks R) : n ≤ R.N R.m := by sorry
