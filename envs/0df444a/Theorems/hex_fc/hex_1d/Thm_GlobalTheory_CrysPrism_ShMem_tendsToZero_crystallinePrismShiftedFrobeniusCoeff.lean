-- Prove2me | Theorems.hex_fc.hex_1d.Thm_GlobalTheory_CrysPrism_ShMem_tendsToZero_crystallinePrismShiftedFrobeniusCoeff
-- name    : GlobalTheory.CrysPrism.ShMem.tendsToZero_crystallinePrismShiftedFrobeniusCoeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:49.244213+00:00
-- url     : https://prove2.me/theorems/fc1d3dce-764f-5a37-9e3a-9e4b7a6aa98c
-- title:
--   Sh Mem: tends To Zero crystalline Prism Shifted Frobenius Coeff
-- statement:
--   The Sh Mem construction uses the tends To Zero crystalline Prism Shifted Frobenius Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TaylorShiftFrobeniusMemDividedTwoVariableGenerat.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TaylorShiftFrobeniusMemDividedTwoVariableGenerat.lean#L74-L78

import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_ce.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorShiftFrobeniusMemDividedTwoVariableGenerat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.ShMem
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a]

theorem GlobalTheory.CrysPrism.ShMem.tendsToZero_crystallinePrismShiftedFrobeniusCoeff {e : ℕ} [NeZero e] (x : (Wq l a)⟦X⟧) : LTo0 l (wSh l a e x) := by sorry
