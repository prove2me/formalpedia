-- Prove2me | Theorems.hex_f5.hex_fa.Thm_Formalism_MainNotions_ModuliIntegralCharts_rules_family_of_uniform
-- name    : Formalism.MainNotions.ModuliIntegralCharts.rules_family_of_uniform
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:05:51.59014+00:00
-- url     : https://prove2.me/theorems/f5fa5c7c-6707-508a-9ab2-944868727ffd
-- title:
--   Moduli Integral Charts: rules family of uniform
-- statement:
--   The Moduli Integral Charts construction uses the rules family of uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ModuliIntegralCharts.lean#L935-L937
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ModuliIntegralCharts.lean#L935-L937

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_91.hex_1c.Def_Formalism_GelfandTransference_EnergyIdentity
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts
open Formalism.BasicNotions NumberField
attribute [instance] CF.fld CF.ultra CF.ac CF.cpl CF.ch0
attribute [instance] Loc.ylAdd Loc.ylMod Loc.ylFree Loc.ylFin Loc.secAdd Loc.atAdd Loc.atFin Loc.thGrp Loc.snAdd
  Loc.snMod Loc.jAdd Loc.jMod Loc.lgAdd
  Loc.lbAdd Loc.ltAdd Loc.tpAdd Loc.omAdd Loc.omMod
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.ModuliIntegralCharts.rules_family_of_uniform {𝒪 : ObjClass} {ka : ℝ} (h : UniformExportStatement 𝒪 ka) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
    (XF : ∀ x (i : Fm.Ix x), Prov (Fm.D x i)) (hO : ∀ x i, 𝒪 (XF x i)) : KudlaFamilyStatement Fm XF ka := by sorry
