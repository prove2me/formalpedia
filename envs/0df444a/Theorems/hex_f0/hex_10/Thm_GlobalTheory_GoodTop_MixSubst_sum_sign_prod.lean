-- Prove2me | Theorems.hex_f0.hex_10.Thm_GlobalTheory_GoodTop_MixSubst_sum_sign_prod
-- name    : GlobalTheory.GoodTop.MixSubst.sum_sign_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:05:54.174903+00:00
-- url     : https://prove2.me/theorems/f0105842-c0a1-55a4-817e-2e9904d9687f
-- title:
--   Mix Subst: sum sign prod
-- statement:
--   The Mix Subst construction uses the sum sign prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffLinearSubstitution.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffLinearSubstitution.lean#L29-L32

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_61.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffLinearSubstitution
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.GoodTop
open GlobalTheory.GoodTop.MixSubst
variable {n : ℕ}

theorem GlobalTheory.GoodTop.MixSubst.sum_sign_prod (J : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → Fin n) :
    ∑ u : Equiv.Perm (Fin n), ((Equiv.Perm.sign u : ℤ) : ℂ) * ∏ i, J (c i) (u i) = (J.submatrix c id).det := by sorry
