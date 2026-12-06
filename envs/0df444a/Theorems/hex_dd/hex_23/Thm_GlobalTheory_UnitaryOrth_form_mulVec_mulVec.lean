-- Prove2me | Theorems.hex_dd.hex_23.Thm_GlobalTheory_UnitaryOrth_form_mulVec_mulVec
-- name    : GlobalTheory.UnitaryOrth.form_mulVec_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:12:30.407058+00:00
-- url     : https://prove2.me/theorems/dd23bfdd-9318-5c23-9a69-14b591b4d066
-- title:
--   Unitary Orth: form mul Vec mul Vec
-- statement:
--   The Unitary Orth construction uses the form mul Vec mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAevalKernelsOrthogonalOfCoprime.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAevalKernelsOrthogonalOfCoprime.lean#L26-L35

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_5c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAevalKernelsOrthogonalOfCoprime
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.UnitaryOrth

theorem GlobalTheory.UnitaryOrth.form_mulVec_mulVec {K : Type} [Field K] (σ : K →+* K) {n : ℕ}
    (γ : Matrix (Fin n) (Fin n) K) (hγ : (γ.map σ)ᵀ * γ = 1) (x z : Fin n → K) :
    ∑ k, σ ((γ *ᵥ x) k) * (γ *ᵥ z) k = ∑ k, σ (x k) * z k := by sorry
