-- Prove2me | Theorems.hex_dd.hex_30.Thm_GlobalTheory_T_hyperbolic_complement_det_nonzero
-- name    : GlobalTheory.T.hyperbolic_complement_det_nonzero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:54:24.349077+00:00
-- url     : https://prove2.me/theorems/dd304281-a946-593a-8139-1073599f5b95
-- title:
--   T: hyperbolic complement det nonzero
-- statement:
--   The T construction uses the hyperbolic complement det nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementDetNonzeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementDetNonzeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_56.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementDetNonzero
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_f4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementDetNonzeroStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hyperbolic_complement_det_nonzero : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E), (∀ e, σ (σ e) = e) → ∀ (n n₁ : ℕ) (J : Matrix (Fin n) (Fin n) E) (J₁ : Matrix (Fin n₁) (Fin n₁) E) (x y : Fin n → E) (ι : Matrix (Fin n) (Fin n₁) E), n = n₁ + 2 → (∀ i j, σ (J j i) = -J i j) → form σ J x x = 0 → form σ J y y = 0 → form σ J x y = 1 → (∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0) → ιᵀ * J * ι.map σ = J₁ → J₁.det ≠ 0 → Matrix.vecMulVec x (J *ᵥ fun i => σ (y i)) - Matrix.vecMulVec y (J *ᵥ fun i => σ (x i)) + ι * (J₁ᵀ)⁻¹ * (J * ι.map σ)ᵀ = 1 := by sorry
