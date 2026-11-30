-- Prove2me | Theorems.hex_dc.hex_a6.Thm_GlobalTheory_CompanionTheory_Centraliser_exists_vec_ann
-- name    : GlobalTheory.CompanionTheory.Centraliser.exists_vec_ann
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:14:14.209086+00:00
-- url     : https://prove2.me/theorems/dca6e09f-dfdb-48a5-a74e-08163b651958
-- title:
--   Centraliser: exists vec ann
-- statement:
--   The Centraliser construction uses the exists vec ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeparableNormCommuting.lean#L23-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeparableNormCommuting.lean#L23-L81

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_a1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqPowOfIrreducible
import Definitions.hex_56.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeparableNormCommuting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Centraliser
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Centraliser.exists_vec_ann (γ : Matrix (Fin n) (Fin n) K) (hs : γ.charpoly.Separable) (q : K[X]) :
    q ∣ γ.charpoly → ∃ v : Fin n → K, (aeval γ q).mulVec v = 0 ∧
      ∀ h : K[X], (aeval γ h).mulVec v = 0 → q ∣ h := by sorry
