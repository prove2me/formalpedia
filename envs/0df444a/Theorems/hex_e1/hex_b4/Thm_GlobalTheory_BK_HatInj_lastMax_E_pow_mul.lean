-- Prove2me | Theorems.hex_e1.hex_b4.Thm_GlobalTheory_BK_HatInj_lastMax_E_pow_mul
-- name    : GlobalTheory.BK.HatInj.lastMax_E_pow_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:54:19.337723+00:00
-- url     : https://prove2.me/theorems/e1b4556f-4f8d-4ba9-aae2-908d81eddc9d
-- title:
--   Hat Inj: last Max E pow mul
-- statement:
--   The Hat Inj construction uses the last Max E pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLastMaxOfMem.lean#L101-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLastMaxOfMem.lean#L101-L111

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_0c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLastMaxOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.HatInj
variable {K : Type} [NormedField K] [IsUltrametricDist K] (l e : ℕ) [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e]

theorem GlobalTheory.BK.HatInj.lastMax_E_pow_mul {h : K⟦X⟧} {d : ℕ}
    (H : LastMax (fun n => ‖coeff n h‖ * rad l (1 / e) ^ n) d) (m : ℕ) :
    LastMax (fun n => ‖coeff n (E K l e ^ m * h)‖ * rad l (1 / e) ^ n) (d + m * e) := by sorry
