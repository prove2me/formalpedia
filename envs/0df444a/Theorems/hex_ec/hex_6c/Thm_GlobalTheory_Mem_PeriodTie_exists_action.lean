-- Prove2me | Theorems.hex_ec.hex_6c.Thm_GlobalTheory_Mem_PeriodTie_exists_action
-- name    : GlobalTheory.Mem.PeriodTie.exists_action
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:37:45.110895+00:00
-- url     : https://prove2.me/theorems/ec6c113b-7191-54e7-a470-64cb9f6ed7ff
-- title:
--   Period Tie: exists action
-- statement:
--   The Period Tie construction uses the exists action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOrderThree.lean#L18-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOrderThree.lean#L18-L52

import Mathlib
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_90.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasRationalTorsionIffMemRange
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateI
import Definitions.hex_fb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrderThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PeriodTie
open PeriodPair GlobalTheory.ConjPoint

theorem GlobalTheory.Mem.PeriodTie.exists_action (L : PeriodPair) (σ : ℂ ≃+* ℂ) (h2 : σ (L.g₂ ^ 3) = L.g₂ ^ 3) (h3 : σ (L.g₃ ^ 2) = L.g₃ ^ 2) :
    ∃ η : ℂ, σ L.g₂ = η ^ 2 * L.g₂ ∧ σ L.g₃ = η ^ 3 * L.g₃ ∧ ∀ t, ∃ t', ∀ c : ℂ, σ c = c →
      (∀ l ∈ L.lattice, c * l ∈ L.lattice) → (c * t ∈ L.lattice ↔ c * t' ∈ L.lattice) ∧
        (c * t ∉ L.lattice → σ (℘[L] (c * t)) = η * ℘[L] (c * t')) := by sorry
