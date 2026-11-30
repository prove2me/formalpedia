-- Prove2me | Theorems.hex_f0.hex_e3.Thm_GlobalTheory_BK_Cycle_domTerm_E_one
-- name    : GlobalTheory.BK.Cycle.domTerm_E_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:53:41.95365+00:00
-- url     : https://prove2.me/theorems/f0e397be-d30b-52fe-b8cb-affb9e0c751c
-- title:
--   Cycle: dom Term E one
-- statement:
--   The Cycle construction uses the dom Term E one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L186-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L186-L199

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]

theorem GlobalTheory.BK.Cycle.domTerm_E_one {l e : ℕ} (he : 0 < e) (hl : ‖(l : K)‖ < 1) : DomTerm 1 (E K l e) e 1 := by sorry
