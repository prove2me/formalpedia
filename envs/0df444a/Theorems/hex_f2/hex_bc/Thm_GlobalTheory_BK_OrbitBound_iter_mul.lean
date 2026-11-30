-- Prove2me | Theorems.hex_f2.hex_bc.Thm_GlobalTheory_BK_OrbitBound_iter_mul
-- name    : GlobalTheory.BK.OrbitBound.iter_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:58:36.043174+00:00
-- url     : https://prove2.me/theorems/f2bc05c9-b874-4721-bd4f-d1c99514a077
-- title:
--   Orbit Bound: iter mul
-- statement:
--   The Orbit Bound construction uses the iter mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxFrobeniusOrbitLengthDiffBoundsZmod.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxFrobeniusOrbitLengthDiffBoundsZmod.lean#L10-L13

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxFrobeniusOrbitLengthDiffBoundsZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Function Finset
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.OrbitBound
variable {e : ℕ} (u : ZMod e)

theorem GlobalTheory.BK.OrbitBound.iter_mul (n : ℕ) (x : ZMod e) : (fun y => u * y)^[n] x = u ^ n * x := by sorry
