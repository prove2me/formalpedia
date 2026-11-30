-- Prove2me | Theorems.hex_e4.hex_b7.Thm_GlobalTheory_BK_OrbitBound_mp_sub_dvd
-- name    : GlobalTheory.BK.OrbitBound.mp_sub_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:05:08.773713+00:00
-- url     : https://prove2.me/theorems/e4b73000-0359-52f9-aa79-10c3b0ead3d3
-- title:
--   Orbit Bound: mp sub dvd
-- statement:
--   The Orbit Bound construction uses the mp sub dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxFrobeniusOrbitLengthDiffBoundsZmod.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxFrobeniusOrbitLengthDiffBoundsZmod.lean#L35-L40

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
variable {a : ℕ} (ha : 0 < a) (hu : u ^ a = 1)
include ha hu

theorem GlobalTheory.BK.OrbitBound.mp_sub_dvd (x y : ZMod e) : minimalPeriod (fun z => u * z) (x - y) ∣
    minimalPeriod (fun z => u * z) x * minimalPeriod (fun z => u * z) y := by sorry
