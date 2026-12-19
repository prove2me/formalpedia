-- Prove2me | Theorems.hex_f1.hex_63.Thm_GlobalTheory_HilbertThetaSeries_EvenLat_Gfac
-- name    : GlobalTheory.HilbertThetaSeries.EvenLat.Gfac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T13:53:17.786338+00:00
-- url     : https://prove2.me/theorems/f163137f-01d6-539e-8ed7-86255d4cfbff
-- title:
--   Even Lat: Gfac
-- statement:
--   The Even Lat construction uses the Gfac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsEvenPositiveDefiniteIntMatrixDetSq.lean#L48-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsEvenPositiveDefiniteIntMatrixDetSq.lean#L48-L63

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_9f.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsEvenPositiveDefiniteIntMatrixDetSq
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.EvenLat

theorem GlobalTheory.HilbertThetaSeries.EvenLat.Gfac (n : ℕ) : Gm ℝ n =
    (Matrix.fromBlocks 1 0 (Cm ℝ n)⁻¹ 1)ᴴ * Matrix.fromBlocks (Cm ℝ n)⁻¹ 0 0 ((n : ℝ) • Cm ℝ n) *
      Matrix.fromBlocks 1 0 (Cm ℝ n)⁻¹ 1 := by sorry
