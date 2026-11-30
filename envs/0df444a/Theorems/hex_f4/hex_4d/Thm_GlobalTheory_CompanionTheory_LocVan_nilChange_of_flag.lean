-- Prove2me | Theorems.hex_f4.hex_4d.Thm_GlobalTheory_CompanionTheory_LocVan_nilChange_of_flag
-- name    : GlobalTheory.CompanionTheory.LocVan.nilChange_of_flag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:26:17.08181+00:00
-- url     : https://prove2.me/theorems/f44ddeec-6345-522c-8e3b-c2c323b9e18e
-- title:
--   Loc Van: nil Change of flag
-- statement:
--   The Loc Van construction uses the nil Change of flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NilradicalChangeOfVariables.lean#L9-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NilradicalChangeOfVariables.lean#L9-L44

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_f5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfCommuteOfSeparable
import Definitions.hex_65.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalChangeOfVariables
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.NilChangeVar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan

theorem GlobalTheory.CompanionTheory.LocVan.nilChange_of_flag : NilChange := by sorry
