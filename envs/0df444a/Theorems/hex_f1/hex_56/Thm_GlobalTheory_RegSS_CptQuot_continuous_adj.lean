-- Prove2me | Theorems.hex_f1.hex_56.Thm_GlobalTheory_RegSS_CptQuot_continuous_adj
-- name    : GlobalTheory.RegSS.CptQuot.continuous_adj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:03:42.815611+00:00
-- url     : https://prove2.me/theorems/f1567767-3ada-57cf-98cb-6e3a21ff7cee
-- title:
--   Cpt Quot: continuous adj
-- statement:
--   The Cpt Quot construction uses the continuous adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicQuotientCompactOfBoundedMatrices.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicQuotientCompactOfBoundedMatrices.lean#L12-L19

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

theorem GlobalTheory.RegSS.CptQuot.continuous_adj {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {n : Type} [Fintype n] [DecidableEq n] (σ : A →+* A) (hσ : Continuous σ) (J : Matrix n n A) :
    Continuous (adj σ J) := by sorry
