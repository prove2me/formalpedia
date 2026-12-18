-- Prove2me | Theorems.hex_e2.hex_0f.Thm_GlobalTheory_TwAtt_normV_eq
-- name    : GlobalTheory.TwAtt.normV_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T10:38:28.772081+00:00
-- url     : https://prove2.me/theorems/e20fbfd9-6151-5ad5-92fe-5f906bc41e17
-- title:
--   Tw Att: norm V eq
-- statement:
--   The Tw Att construction uses the norm V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharpolySmulMap.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharpolySmulMap.lean#L12-L13

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_fd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharpolySmulMap
import Theorems.hex_d5.hex_23.Thm_GlobalTheory_ToricDistribution_normV_eq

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

theorem GlobalTheory.TwAtt.normV_eq (v : HeightOneSpectrum (𝓞 ℚ)) : normV v = Ideal.absNorm v.asIdeal := by sorry
