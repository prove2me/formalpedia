-- Prove2me | Theorems.hex_f6.hex_28.Thm_Formalism_MainNotions_LemmaBAlt_mem_goodSub
-- name    : Formalism.MainNotions.LemmaBAlt.mem_goodSub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:05:14.523883+00:00
-- url     : https://prove2.me/theorems/f6289310-e4f4-49b1-be67-c5f7a1657d8e
-- title:
--   Lemma BAlt: mem good Sub
-- statement:
--   The Lemma BAlt construction uses the mem good Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L40-L43

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {O : Type} [CommRing O] [IsDomain O] {σ : Type}

theorem Formalism.MainNotions.LemmaBAlt.mem_goodSub {w : O} {δ : (σ →₀ ℕ) → ℕ} {h0 : δ 0 = 0} {hadd : ∀ a b, δ (a + b) = δ a + δ b}
    {P : MvPolynomial σ (KK O)} :
    P ∈ goodSub w δ h0 hadd ↔ ∀ m, ∃ a : O, P.coeff m = algebraMap O (KK O) (w ^ δ m * a) := by sorry
