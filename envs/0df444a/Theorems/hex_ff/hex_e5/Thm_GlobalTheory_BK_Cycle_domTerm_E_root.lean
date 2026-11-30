-- Prove2me | Theorems.hex_ff.hex_e5.Thm_GlobalTheory_BK_Cycle_domTerm_E_root
-- name    : GlobalTheory.BK.Cycle.domTerm_E_root
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:54:05.468432+00:00
-- url     : https://prove2.me/theorems/ffe58cf2-fcd1-4c1e-990e-b776e928d5d2
-- title:
--   Cycle: dom Term E root
-- statement:
--   The Cycle construction uses the dom Term E root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L202-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L202-L211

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

theorem GlobalTheory.BK.Cycle.domTerm_E_root {l e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (hre : r ^ e = ‖(l : K)‖) :
    DomTerm r (E K l e) 0 (r ^ e) := by sorry
