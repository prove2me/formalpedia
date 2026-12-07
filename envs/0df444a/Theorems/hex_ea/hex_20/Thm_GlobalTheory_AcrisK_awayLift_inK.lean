-- Prove2me | Theorems.hex_ea.hex_20.Thm_GlobalTheory_AcrisK_awayLift_inK
-- name    : GlobalTheory.AcrisK.awayLift_inK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:20:05.362499+00:00
-- url     : https://prove2.me/theorems/ea200de3-55f4-5828-b262-eeea01f8e3fc
-- title:
--   Acris K: away Lift in K
-- statement:
--   The Acris K construction uses the away Lift in K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsKerPowDvd.lean#L278-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsKerPowDvd.lean#L278-L281

import Mathlib
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_dc.hex_12.Thm_GlobalTheory_MemLoc_TFil_isUnit_l
import Theorems.hex_b4.hex_b5.Thm_GlobalTheory_RingBasics_isUnit_l
import Theorems.hex_19.hex_3c.Thm_PrimeIsUnit_Bridge_RingBasics_isUnit_l
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.DiscEval
open GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AcrisK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
variable (K)
variable {K}

theorem GlobalTheory.AcrisK.awayLift_inK (s : CK K →+* CK K) (hs : ∀ c, s (inI K c) = inI K c) (c : ↥K.1) :
    awayLift ((toB K).comp s) (isUnit_l K) (inK K c) = inK K c := by sorry
