-- Prove2me | Theorems.hex_f9.hex_59.Thm_P2M_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_oev_smul__ba562a6701f8
-- name    : P2M_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_oev_smul__ba562a6701f8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:44:50.350749+00:00
-- url     : https://prove2.me/theorems/f9590a04-77b3-5f52-92f6-22b64bfe25ea
-- title:
--   P2 M Formalism L2 SG Pf Nc Val Vol UTr Tr W oev smul  ba562a6701f8: P2 M Formalism L2 SG Pf Nc Val Vol UTr Tr W oev smul  ba562a6701f8
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Val Vol UTr Tr W oev smul  ba562a6701f8 construction uses the P2 M Formalism L2 SG Pf Nc Val Vol UTr Tr W oev smul  ba562a6701f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUTr.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUTr.lean#L66-L68

import Mathlib
import Definitions.hex_d5.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ContinuousTrESymm
import Definitions.hex_48.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiffProd
import Definitions.hex_e9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.VolUTr
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcVal.VolUTr.TrW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))

theorem P2M_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_oev_smul__ba562a6701f8 {c : Fv F v} (hc : c ∈ v.adicCompletionIntegers F) {x : Fv F v ⊗[F] E}
    (hx : x ∈ OEv (E := E) v) : c • x ∈ OEv (E := E) v := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcVal».«VolUTr».«TrW».«oev_smul'» := P2M_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_oev_smul__ba562a6701f8
