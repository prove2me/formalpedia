-- Prove2me | Theorems.hex_fa.hex_f2.Thm_GlobalTheory_MomN_MahlerProd_cop_Pn
-- name    : GlobalTheory.MomN.MahlerProd.cop_Pn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:00:08.535174+00:00
-- url     : https://prove2.me/theorems/faf2c290-6dcb-4bad-ad96-806d4e4f3a65
-- title:
--   Mahler Prod: cop Pn
-- statement:
--   The Mahler Prod construction uses the cop Pn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L244-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L244-L257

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
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.MomN.MahlerProd.cop_Pn (n : κ → ℕ) :
    cop (Pn n) = ∑ k ∈ Fintype.piFinset (fun i => Finset.range (n i + 1)),
      rename Sum.inl (Pn k) * rename Sum.inr (Pn (fun i => n i - k i)) := by sorry
