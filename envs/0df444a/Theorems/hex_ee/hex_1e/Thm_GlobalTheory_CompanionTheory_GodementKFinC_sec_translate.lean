-- Prove2me | Theorems.hex_ee.hex_1e.Thm_GlobalTheory_CompanionTheory_GodementKFinC_sec_translate
-- name    : GlobalTheory.CompanionTheory.GodementKFinC.sec_translate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:05:52.819216+00:00
-- url     : https://prove2.me/theorems/ee1e726d-5675-5414-9390-bd673a71f0da
-- title:
--   Godement KFin C: sec translate
-- statement:
--   The Godement KFin C construction uses the sec translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeKFixed.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeKFixed.lean#L60-L67

import Mathlib
import Definitions.hex_a0.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_TemperedDerivatives_StepsD
import Definitions.hex_05.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzStable
import Definitions.hex_d8.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeKFixed
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3.K Ad3.K.LC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementKFinC
open GlobalTheory.CompanionTheory.GodementSectionC

theorem GlobalTheory.CompanionTheory.GodementKFinC.sec_translate (k : ℕ) (Ψ Ψ₀ : Sw) (g o : GL (Fin 3) ℂ)
    (ho : ‖(o : Matrix (Fin 3) (Fin 3) ℂ).det‖ = 1)
    (hΨ : ∀ (X : M23) (q : Fin 2 → ℂ),
      Ψ₀ (X, q) = Ψ (Matrix.of.symm (Matrix.of X * (o : Matrix (Fin 3) (Fin 3) ℂ)), q)) :
    sec k Ψ (g * o) = sec k Ψ₀ g := by sorry
