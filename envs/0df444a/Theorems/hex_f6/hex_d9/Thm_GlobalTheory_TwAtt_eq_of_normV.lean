-- Prove2me | Theorems.hex_f6.hex_d9.Thm_GlobalTheory_TwAtt_eq_of_normV
-- name    : GlobalTheory.TwAtt.eq_of_normV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:55:08.38132+00:00
-- url     : https://prove2.me/theorems/f6d951d6-e84b-5115-9657-05502917c0b6
-- title:
--   Tw Att: eq of norm V
-- statement:
--   The Tw Att construction uses the eq of norm V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharpolySmulMap.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharpolySmulMap.lean#L36-L49

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_fd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharpolySmulMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 CongruenceSubgroup
open scoped Matrix MatrixGroups ModularForm
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.TwAtt

theorem GlobalTheory.TwAtt.eq_of_normV {v v' : HeightOneSpectrum (𝓞 ℚ)} (h : ((normV v : ℕ) : 𝓞 ℚ) ∈ v'.asIdeal) : v' = v := by sorry
