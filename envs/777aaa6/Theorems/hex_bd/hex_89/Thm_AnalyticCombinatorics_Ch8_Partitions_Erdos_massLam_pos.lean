-- Prove2me | Theorems.hex_bd.hex_89.Thm_AnalyticCombinatorics_Ch8_Partitions_Erdos_massLam_pos
-- name    : AnalyticCombinatorics.Ch8.Partitions.Erdos.massLam_pos
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-28T16:17:44.034865+00:00
-- url     : https://prove2.me/theorems/bd89e437-4592-438d-96ee-1653d4678d07
-- title:
--   Supporting lemma: massLam pos
-- statement:
--   Supporting lemma from AnalyticCombinatorics/Ch8/Partitions/MassRateMoments.lean.
--
--   The full literal source contract is:
--
--   ```lean
--   lemma massLam_pos : 0 < massLam
--   ```
-- source:
--   https://github.com/xiangyazi24/AnalyticCombinatorics/blob/f6f3f1cebdae245a61d9d71e6b47c69fbd096fe3/AnalyticCombinatorics/Ch8/Partitions/MassRateMoments.lean#L35. Source code: Apache-2.0; https://github.com/xiangyazi24/AnalyticCombinatorics/blob/f6f3f1cebdae245a61d9d71e6b47c69fbd096fe3/LICENSE

import Definitions.hex_1b.hex_d9.Def_AnalyticCombinatorics_Ch8_Partitions_SigmaRecurrence
import Definitions.hex_45.hex_49.Def_AnalyticCombinatorics_Ch8_Partitions_UpperBound
import Definitions.hex_5f.hex_25.Def_AnalyticCombinatorics_Ch8_Partitions_ErdosKernel
import Definitions.hex_4f.hex_4d.Def_AnalyticCombinatorics_Ch8_Partitions_MassRateMoments
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
/-!
# Mass-rate campaign: Lambert moments — definitions and the central cancellation (R8)

The critical-path brick `|kernelMass n − 1| = O(1/n)` goes through smoothed Lambert
moments `M_r(t) = Σ_m m^r σ(m) e^{−tm}` (NOT a refined pointwise summatory, which cannot
have an `o(x)` secondary at integers because of the `σ(n)` jumps).  This file banks the
definitions, the saddle parameter `λ = C/2` with `λ² = π²/6`, the Bose kernel with its
regularization, and the central algebraic cancellation of the `n^{−1/2}` coefficients:

  `−1/(2λ) + 2Z/λ³ − (C/8)·6Z/λ⁴ = 0`  (`Z = λ²`, `C = 2λ`).

Opus-authored.
-/

set_option maxHeartbeats 400000

open Filter Finset
open scoped BigOperators Topology

open AnalyticCombinatorics AnalyticCombinatorics.Ch8 AnalyticCombinatorics.Ch8.Partitions AnalyticCombinatorics.Ch8.Partitions.Erdos

theorem AnalyticCombinatorics.Ch8.Partitions.Erdos.massLam_pos : 0 < massLam := by sorry
