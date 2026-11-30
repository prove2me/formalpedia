-- Prove2me | Theorems.hex_e1.hex_73.Thm_GlobalTheory_SubalgebraMulVecZero_mulVec_frac_eq_zero
-- name    : GlobalTheory.SubalgebraMulVecZero.mulVec_frac_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:02:13.068223+00:00
-- url     : https://prove2.me/theorems/e173e70b-4adb-49dc-a20b-9983faa1cdd9
-- title:
--   Subalgebra Mul Vec Zero: mul Vec frac eq zero
-- statement:
--   The Subalgebra Mul Vec Zero construction uses the mul Vec frac eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MulVecEqZeroOfSubalgebra.lean#L5-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MulVecEqZeroOfSubalgebra.lean#L5-L29

import Mathlib
import Definitions.hex_34.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulVecEqZeroOfSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SubalgebraMulVecZero

theorem GlobalTheory.SubalgebraMulVecZero.mulVec_frac_eq_zero {B : Type} [CommRing B] [IsDomain B] {ι κ : Type} [Fintype ι]
    (A : Matrix κ ι B) (hA : ∀ u : ι → B, A.mulVec u = 0 → u = 0)
    (v : ι → FractionRing B)
    (hv : (A.map (algebraMap B (FractionRing B))).mulVec v = 0) : v = 0 := by sorry
