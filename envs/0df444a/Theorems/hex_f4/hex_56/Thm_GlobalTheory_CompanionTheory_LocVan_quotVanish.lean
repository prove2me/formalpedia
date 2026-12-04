-- Prove2me | Theorems.hex_f4.hex_56.Thm_GlobalTheory_CompanionTheory_LocVan_quotVanish
-- name    : GlobalTheory.CompanionTheory.LocVan.quotVanish
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:07:34.484304+00:00
-- url     : https://prove2.me/theorems/f4562df9-578c-5746-a764-387d5cdadc7c
-- title:
--   Loc Van: quot Vanish
-- statement:
--   The Loc Van construction uses the quot Vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuotientVanishing.lean#L19-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuotientVanishing.lean#L19-L55

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_38.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBasisDiagonalTwistedCentralizerStatement
import Definitions.hex_22.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjCompactOfDiagonalNilradicalStatement
import Definitions.hex_98.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnfoldWeightedAverageStatement
import Definitions.hex_a7.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalTranslationMeasurePreservingStatement
import Definitions.hex_a7.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjTwistedCentralizerStatement
import Definitions.hex_1e.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightNilradicalIntegralOneStatement
import Definitions.hex_72.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan

theorem GlobalTheory.CompanionTheory.LocVan.quotVanish : QuotVanish := by sorry
