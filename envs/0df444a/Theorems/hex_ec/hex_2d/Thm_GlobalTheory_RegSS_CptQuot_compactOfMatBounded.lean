-- Prove2me | Theorems.hex_ec.hex_2d.Thm_GlobalTheory_RegSS_CptQuot_compactOfMatBounded
-- name    : GlobalTheory.RegSS.CptQuot.compactOfMatBounded
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:03:49.53387+00:00
-- url     : https://prove2.me/theorems/ec2d6981-0d9a-484b-a2d4-4ab57b8c5e05
-- title:
--   Cpt Quot: compact Of Mat Bounded
-- statement:
--   The Cpt Quot construction uses the compact Of Mat Bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicQuotientCompactOfBoundedMatrices.lean#L67-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicQuotientCompactOfBoundedMatrices.lean#L67-L116

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_92.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicQuotientCompactOfBoundedMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG NumberField GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms GlobalTheory.RegSS
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.CptQuot

theorem GlobalTheory.RegSS.CptQuot.compactOfMatBounded (hL : TensorLattice) : CompactOfMatBounded := by sorry
