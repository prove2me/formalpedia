-- Prove2me | Theorems.hex_e4.hex_fd.Thm_GlobalTheory_ZarhinFam_polUnit_coe
-- name    : GlobalTheory.ZarhinFam.polUnit_coe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:44:00.942407+00:00
-- url     : https://prove2.me/theorems/e4fd6f59-a903-4a1c-bda7-d3d2e8560b8a
-- title:
--   Zarhin Fam: pol Unit coe
-- statement:
--   The Zarhin Fam construction uses the pol Unit coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolUnitNeZero.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolUnitNeZero.lean#L13-L15

import Mathlib
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
import Definitions.hex_a5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolUnitNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam

theorem GlobalTheory.ZarhinFam.polUnit_coe (d : ℕ) :
    ((polUnit d : ord d) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ) = single (Sum.inl 0) (Sum.inr 0) 1 := by sorry

attribute [defeq] GlobalTheory.ZarhinFam.polUnit_coe
