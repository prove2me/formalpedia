-- Prove2me | Theorems.hex_df.hex_1a.Thm_GlobalTheory_TwAtt_normV_prime
-- name    : GlobalTheory.TwAtt.normV_prime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T10:40:09.411495+00:00
-- url     : https://prove2.me/theorems/df1abe7f-92ee-5f29-8ea9-f761441b5aaf
-- title:
--   Tw Att: norm V prime
-- statement:
--   The Tw Att construction uses the norm V prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharpolySmulMap.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharpolySmulMap.lean#L24-L34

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

theorem GlobalTheory.TwAtt.normV_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (normV v).Prime := by sorry
