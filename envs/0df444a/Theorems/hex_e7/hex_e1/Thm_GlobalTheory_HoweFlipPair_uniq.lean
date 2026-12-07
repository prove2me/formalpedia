-- Prove2me | Theorems.hex_e7.hex_e1.Thm_GlobalTheory_HoweFlipPair_uniq
-- name    : GlobalTheory.HoweFlipPair.uniq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:00:05.014644+00:00
-- url     : https://prove2.me/theorems/e7e1318d-fde4-507f-9676-89650dc721fd
-- title:
--   Howe Flip Pair: uniq
-- statement:
--   The Howe Flip Pair construction uses the uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothUnitaryHomSpaceDimension.lean#L170-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothUnitaryHomSpaceDimension.lean#L170-L196

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguezStatement
import Definitions.hex_39.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairContragredientQuotientStatement
import Definitions.hex_35.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexiveStatement
import Definitions.hex_4e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaCorrespondenceLargeRank
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_be.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothUnitaryHomSpaceDimension
import Theorems.hex_fc.hex_9e.Thm_PI_KoszulExact_uniq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.SplitFlip Matrix
open scoped TensorProduct
open GlobalTheory.HoweFlipPair

theorem GlobalTheory.HoweFlipPair.uniq : GlobalTheory.ThK.KP → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (ν α : kˣ →* ℂˣ), GlobalTheory.KSplit.IsSmU ν → GlobalTheory.KSplit.IsSmU α →
    ∀ (U V V' : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
      (π : Representation ℂ (GL (Fin d) k) U) (ρ : Representation ℂ (GL (Fin n) k) V) (ρ' : Representation ℂ (GL (Fin n) k) V'),
      π.IsIrreducible → GlobalTheory.PRep.IsAdmissible π → ρ.IsIrreducible → ρ'.IsIrreducible →
      ∀ (P : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin d) k) →ₗ[ℂ] U →ₗ[ℂ] V) (P' : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin d) k) →ₗ[ℂ] U →ₗ[ℂ] V'),
        P ≠ 0 → P' ≠ 0 →
        (∀ (g : GL (Fin n) k) (h : GL (Fin d) k) (Ψ Ψ' : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin d) k)),
          (Ψ' : Matrix (Fin n) (Fin d) k → ℂ) = GlobalTheory.SplitFlip.omB ν α g h Ψ → ∀ u, P Ψ' (π h u) = ρ g (P Ψ u)) →
        (∀ (g : GL (Fin n) k) (h : GL (Fin d) k) (Ψ Ψ' : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin d) k)),
          (Ψ' : Matrix (Fin n) (Fin d) k → ℂ) = GlobalTheory.SplitFlip.omB ν α g h Ψ → ∀ u, P' Ψ' (π h u) = ρ' g (P' Ψ u)) →
        Nonempty (ρ.Equiv ρ') := by sorry
