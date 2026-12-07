-- Prove2me | Theorems.hex_ff.hex_91.Thm_GlobalTheory_CompanionTheory_HalfInt_local_id
-- name    : GlobalTheory.CompanionTheory.HalfInt.local_id
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:53.079664+00:00
-- url     : https://prove2.me/theorems/ff91022b-87fe-56b4-a5fa-b6f1ce7ddd89
-- title:
--   Half Int: local id
-- statement:
--   The Half Int construction uses the local id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L102-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L102-L135

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_d3.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharpolyFactorCoeffZeroValuationEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open scoped NumberTheorySymbols
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt
variable {M : ℕ}

theorem GlobalTheory.CompanionTheory.HalfInt.local_id {a : ℕ → ℂ} {X Jp : ℂ} (hJ : Jp ^ 2 = 1) (hX : ‖X‖ < 1) (h0 : a 0 = 1)
    (h1 : ∀ j, a (j + 1) = 1 + Jp) : (∑' j : ℕ, a j * X ^ j) / (1 + X) = (1 - Jp * X)⁻¹ := by sorry
