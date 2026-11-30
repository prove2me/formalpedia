-- Prove2me | Theorems.hex_f8.hex_c7.Thm_P2M_GlobalTheory_mul_transvection_apply__d6c2ba173614
-- name    : P2M_GlobalTheory_mul_transvection_apply__d6c2ba173614
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:39:56.722181+00:00
-- url     : https://prove2.me/theorems/f8c733a6-f0a8-406e-b853-97f302c924a4
-- title:
--   P2 M Global Theory mul transvection apply  d6c2ba173614: P2 M Global Theory mul transvection apply  d6c2ba173614
-- statement:
--   The P2 M Global Theory mul transvection apply  d6c2ba173614 construction uses the P2 M Global Theory mul transvection apply  d6c2ba173614 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitriangularInductionTransvection.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitriangularInductionTransvection.lean#L6-L12

import Mathlib
import Definitions.hex_3f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitriangularInductionTransvection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem P2M_GlobalTheory_mul_transvection_apply__d6c2ba173614 {n : ℕ} (a b : Fin n) (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    (M * transvection a b c) x y = M x y + if y = b then M x a * c else 0 := by sorry

alias «GlobalTheory».«mul_transvection_apply'» := P2M_GlobalTheory_mul_transvection_apply__d6c2ba173614
