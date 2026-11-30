-- Prove2me | Theorems.hex_ed.hex_2c.Thm_GlobalTheory_CompanionTheory_PhiGpZero_mir_zero_eq_one
-- name    : GlobalTheory.CompanionTheory.PhiGpZero.mir_zero_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:31:15.127906+00:00
-- url     : https://prove2.me/theorems/ed2cc51d-f0ee-40e2-b0cd-c65143ac9eb9
-- title:
--   Phi Gp Zero: mir zero eq one
-- statement:
--   The Phi Gp Zero construction uses the mir zero eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiProductRankZeroTrivial.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiProductRankZeroTrivial.lean#L15-L23

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHGPIffParabolic
import Definitions.hex_a0.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotent
import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductRankZeroTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PhiGpZero
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.PhiGpZero.mir_zero_eq_one (p : Mir k 0) : p = 1 := by sorry
