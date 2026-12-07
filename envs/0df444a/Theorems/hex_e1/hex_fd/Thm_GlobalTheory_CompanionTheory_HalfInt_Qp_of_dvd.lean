-- Prove2me | Theorems.hex_e1.hex_fd.Thm_GlobalTheory_CompanionTheory_HalfInt_Qp_of_dvd
-- name    : GlobalTheory.CompanionTheory.HalfInt.Qp_of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:07.750086+00:00
-- url     : https://prove2.me/theorems/e1fd8861-aa92-5490-b870-abfe33921f13
-- title:
--   Half Int: Qp of dvd
-- statement:
--   The Half Int construction uses the Qp of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L143-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L143-L154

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

theorem GlobalTheory.CompanionTheory.HalfInt.Qp_of_dvd (hN : N2) (c : DirichletCharacter ℂ M) (n : ℤ) {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (s : ℂ) : Qp c n p s = 1 := by sorry
