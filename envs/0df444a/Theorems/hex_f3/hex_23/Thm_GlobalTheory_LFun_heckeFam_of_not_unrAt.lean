-- Prove2me | Theorems.hex_f3.hex_23.Thm_GlobalTheory_LFun_heckeFam_of_not_unrAt
-- name    : GlobalTheory.LFun.heckeFam_of_not_unrAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:21:54.784908+00:00
-- url     : https://prove2.me/theorems/f323143d-bdc2-55ef-9382-09c67593aca1
-- title:
--   LFun: hecke Fam of not unr At
-- statement:
--   The LFun construction uses the hecke Fam of not unr At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L305-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L305-L306

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.LFun.heckeFam_of_not_unrAt {χ : HChar K} {w : HeightOneSpectrum (𝓞 K)} (h : ¬ χ.UnrAt w) :
    heckeFam χ w = 0 := by sorry
