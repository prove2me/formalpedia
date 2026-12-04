-- Prove2me | Theorems.hex_fb.hex_a0.Thm_GlobalTheory_JSW_schur_eq_jtDet
-- name    : GlobalTheory.JSW.schur_eq_jtDet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:18.172497+00:00
-- url     : https://prove2.me/theorems/fba0769f-3a89-5dbe-997e-8acbb4f2d986
-- title:
--   JSW: schur eq jt Det
-- statement:
--   The JSW construction uses the schur eq jt Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurEqJtDet.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurEqJtDet.lean#L25-L26

import Mathlib
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JSW

theorem GlobalTheory.JSW.schur_eq_jtDet (n : ℕ) (l : Fin n → ℕ) :
    schur n l = jtDet n (fun k => MvPolynomial.hsymm (Fin n) ℤ k) l := by sorry
