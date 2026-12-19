-- Prove2me | Theorems.hex_e8.hex_35.Thm_GlobalTheory_KillsMuOrd_charPow_sub_one_eq_one
-- name    : GlobalTheory.KillsMuOrd.charPow_sub_one_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:48:41.588738+00:00
-- url     : https://prove2.me/theorems/e8351562-58db-5a39-b690-187ab13c7159
-- title:
--   Kills Mu Ord: char Pow sub one eq one
-- statement:
--   The Kills Mu Ord construction uses the char Pow sub one eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharacterPowPredEqOneOfKillsPrimeRoots.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharacterPowPredEqOneOfKillsPrimeRoots.lean#L38-L42

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_dd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterPowPredEqOneOfKillsPrimeRoots
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.KillsMuOrd

theorem GlobalTheory.KillsMuOrd.charPow_sub_one_eq_one : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (l : ℕ) [Fact l.Prime] (C : Type) [Monoid C]
    (χ : G ℚ Ω →* C) (s : G ℚ Ω), KillsMu l χ → χ s ^ (l - 1) = 1 := by sorry
