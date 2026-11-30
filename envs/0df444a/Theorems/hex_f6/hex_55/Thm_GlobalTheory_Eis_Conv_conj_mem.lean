-- Prove2me | Theorems.hex_f6.hex_55.Thm_GlobalTheory_Eis_Conv_conj_mem
-- name    : GlobalTheory.Eis.Conv.conj_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:14:01.449533+00:00
-- url     : https://prove2.me/theorems/f655ce6f-943d-5c42-9a28-46b733b1f778
-- title:
--   Conv: conj mem
-- statement:
--   The Conv construction uses the conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L38-L47

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {A : Type} [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  (e : n ⊕ n ≃ ι)
variable [Invertible (2 : A)]

theorem GlobalTheory.Eis.Conv.conj_mem (x : GL ι A) (h : (x.1.submatrix e e).toBlocks₂₁ = 0) :
    (cayley e)⁻¹ * x * cayley e ∈ stabGL (diagSub A e) := by sorry
