-- Prove2me | Theorems.hex_e7.hex_32.Thm_GlobalTheory_HilbertThetaSeries_EvenLat_exists_latD
-- name    : GlobalTheory.HilbertThetaSeries.EvenLat.exists_latD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:37:29.327946+00:00
-- url     : https://prove2.me/theorems/e732ad19-2f06-5ccb-aef3-cf92bb79e2a6
-- title:
--   Even Lat: exists lat D
-- statement:
--   The Even Lat construction uses the exists lat D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsEvenPositiveDefiniteIntMatrixDetSq.lean#L291-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsEvenPositiveDefiniteIntMatrixDetSq.lean#L291-L298

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_9f.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsEvenPositiveDefiniteIntMatrixDetSq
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

theorem GlobalTheory.HilbertThetaSeries.EvenLat.exists_latD : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ (G S : Matrix (Fin (p - 1) ⊕ Fin (p - 1)) (Fin (p - 1) ⊕ Fin (p - 1)) ℤ) (t : ℕ), LatD p G S t := by sorry
