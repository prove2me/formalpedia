-- Prove2me | Theorems.hex_de.hex_05.Thm_GlobalTheory_Dec_GelfSepProof_multiset_eq
-- name    : GlobalTheory.Dec.GelfSepProof.multiset_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:43:00.47115+00:00
-- url     : https://prove2.me/theorems/de05a70e-0723-5499-b3ae-3fc7d949e9b7
-- title:
--   Gelf Sep Proof: multiset eq
-- statement:
--   The Gelf Sep Proof construction uses the multiset eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MultisetEq.lean#L120-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MultisetEq.lean#L120-L148

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MultisetEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.GelfSepProof
open Polynomial

theorem GlobalTheory.Dec.GelfSepProof.multiset_eq {n : ℕ} (f g f' g' : Fin n → ℂ)
    (h : (∏ a, (1 - C (f a) * X)) * ∏ a, (1 - C (g a) * X) =
      (∏ a, (1 - C (f' a) * X)) * ∏ a, (1 - C (g' a) * (X : ℂ[X]))) :
    univ.val.map f + univ.val.map g = univ.val.map f' + univ.val.map g' := by sorry
