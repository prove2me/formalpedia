-- Prove2me | Theorems.hex_f3.hex_a9.Thm_GlobalTheory_JSW_jacobi_trudi_det_pad_zeros
-- name    : GlobalTheory.JSW.jacobi_trudi_det_pad_zeros
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:24.914291+00:00
-- url     : https://prove2.me/theorems/f3a9c567-5bb6-5c2b-830d-36908959e642
-- title:
--   JSW: jacobi trudi det pad zeros
-- statement:
--   The JSW construction uses the jacobi trudi det pad zeros property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurPolynomialPadZerosEqJacobiTrudiDeterminant.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurPolynomialPadZerosEqJacobiTrudiDeterminant.lean#L8-L37

import Mathlib
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_dc.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurPolynomialPadZerosEqJacobiTrudiDeterminant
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

theorem GlobalTheory.JSW.jacobi_trudi_det_pad_zeros {A : Type*} [CommRing A] (h : ℕ → A) (h0 : h 0 = 1) {m n : ℕ} (hmn : m ≤ n)
    (l : Fin m → ℕ) : jtDet n h (padTo hmn l) = jtDet m h l := by sorry
