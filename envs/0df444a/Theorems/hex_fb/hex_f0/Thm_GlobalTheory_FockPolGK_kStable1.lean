-- Prove2me | Theorems.hex_fb.hex_f0.Thm_GlobalTheory_FockPolGK_kStable1
-- name    : GlobalTheory.FockPolGK.kStable1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:24:21.002435+00:00
-- url     : https://prove2.me/theorems/fbf0f6dd-ad23-4438-a7d1-1a13228efc49
-- title:
--   Fock Pol GK: k Stable1
-- statement:
--   The Fock Pol GK construction uses the k Stable1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockPolynomialsLocallyFiniteRationalWeights.lean#L69-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockPolynomialsLocallyFiniteRationalWeights.lean#L69-L80

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockPolGK

theorem GlobalTheory.FockPolGK.kStable1 (p q r s d : ℕ) :
    KStable (fockAct1 p q r s) (restrictTotalDegree (Ix p q × Ix r s) ℂ d) := by sorry
