-- Prove2me | Theorems.hex_fd.hex_80.Thm_GlobalTheory_DetEqv_BlockForm_eq_zero_of_vanishAt
-- name    : GlobalTheory.DetEqv.BlockForm.eq_zero_of_vanishAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:57:47.334487+00:00
-- url     : https://prove2.me/theorems/fd80e450-4552-5f36-8117-6d6a5c9910ff
-- title:
--   Block Form: eq zero of vanish At
-- statement:
--   The Block Form construction uses the eq zero of vanish At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalBlock.lean#L93-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalBlock.lean#L93-L116

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalBlock
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.BlockForm
variable {k : Type} [Field k] [TopologicalSpace k]

theorem GlobalTheory.DetEqv.BlockForm.eq_zero_of_vanishAt : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (x m n : ℕ), GlobalTheory.DetEqv.VanishAt k n → n < m → ∀ μ : kˣ →* ℂˣ, (∀ t : ℝ, μ ≠ GlobalTheory.SmGL.absPow k (t : ℂ)) →
    ∀ L : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin (x + m)) k) →ₗ[ℂ] ℂ,
      (∀ (g : GL (Fin (![x, m] 1)) k) (Φ Φ' : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin (x + m)) k)),
        (∀ X : Matrix (Fin n) (Fin (x + m)) k, (Φ' : Matrix (Fin n) (Fin (x + m)) k → ℂ) X =
          (Φ : Matrix (Fin n) (Fin (x + m)) k → ℂ) (X * ((GlobalTheory.SmGL.leviEmb k (GlobalTheory.ThK.MidJac.e2 x m)
            (Pi.mulSingle (1 : Fin 2) g) : GL (Fin (x + m)) k) : Matrix (Fin (x + m)) (Fin (x + m)) k))) →
        L Φ' = (μ (Matrix.GeneralLinearGroup.det g) : ℂ) * L Φ) →
      L = 0 := by sorry
