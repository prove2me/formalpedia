-- Prove2me | Theorems.hex_df.hex_a0.Thm_GlobalTheory_MomN_MahlerProd_aeval_descPochhammer
-- name    : GlobalTheory.MomN.MahlerProd.aeval_descPochhammer
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:59:38.596681+00:00
-- url     : https://prove2.me/theorems/dfa0a0e2-89ea-566f-adf9-6ed291190959
-- title:
--   Mahler Prod: aeval desc Pochhammer
-- statement:
--   The Mahler Prod construction uses the aeval desc Pochhammer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L216-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L216-L218

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
open MvPolynomial

theorem GlobalTheory.MomN.MahlerProd.aeval_descPochhammer {R : Type} [CommRing R] [Algebra ℂ R] (z : R) (k : ℕ) :
    Polynomial.aeval z (descPochhammer ℂ k) = (descPochhammer ℤ k).smeval z := by sorry
