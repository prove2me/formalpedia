-- Prove2me | Theorems.hex_fe.hex_99.Thm_Formalism_L2_Pj_realPtSt_of_NZ
-- name    : Formalism.L2.Pj.realPtSt_of_NZ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:45:21.371308+00:00
-- url     : https://prove2.me/theorems/fe9991f6-4384-5422-bf3c-5aeac5ce9506
-- title:
--   Pj: real Pt St of NZ
-- statement:
--   The Pj construction uses the real Pt St of NZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RealPtPf.lean#L114-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RealPtPf.lean#L114-L122

import Definitions.hex_9c.hex_13.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValuedUnif
import Definitions.hex_0c.hex_6d.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtGeo
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSInst
import Definitions.hex_d4.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComplPf
import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7} {T : Top D}
variable (j : ℕ)
variable {D : D7} {T : Top D}

theorem Formalism.L2.Pj.realPtSt_of_NZ {h : LawsP T} {j : ℕ} {hj : InR D j} {hG : GenFrEx (T.Q.Xo j) T.Q.c} {ka wL wF : WeightFamilies.Wt D j}
    {G : GlobalFamilyData (recPlus h j hj) ka wL wF} {la : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO)}
    {hU : IsUnif (OsK (recPlus h j hj) la G.w) (unifO (recPlus h j hj) la G.N)} [∀ ζ : PtsG G la, IsDVRAt ζ]
    (hR : RealPtNZSt h j hj hG G la hU) :
    @RealPtSt D (recB h.toLawsCore) T.G.P j (recPJ h j hj) (extAll h j hj) (intAtExt_extAll h j hj) ka wL wF G la hU
      ‹∀ ζ : PtsG G la, IsDVRAt ζ› := by sorry
