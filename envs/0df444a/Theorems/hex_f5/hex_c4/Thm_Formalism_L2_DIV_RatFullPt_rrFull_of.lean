-- Prove2me | Theorems.hex_f5.hex_c4.Thm_Formalism_L2_DIV_RatFullPt_rrFull_of
-- name    : Formalism.L2.DIV.RatFullPt.rrFull_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:36:45.439881+00:00
-- url     : https://prove2.me/theorems/f5c40f1a-360f-5a36-9ba8-22194fac7776
-- title:
--   Rat Full Pt: rr Full of
-- statement:
--   The Rat Full Pt construction uses the rr Full of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/RationalColumns/BuRationalOf.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/RationalColumns/BuRationalOf.lean#L14-L24

import Definitions.hex_02.hex_bb.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_RationalColumns_ColFacts
import Definitions.hex_7d.hex_c8.Def_Formalism_LocalToGlobal_Divisibility_TupUsed
import Definitions.hex_73.hex_be.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_RationalColumns_BuRationalOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.RatFullPt
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl K Y cX}

theorem Formalism.L2.DIV.RatFullPt.rrFull_of (P : RowSideFamily ex) (hF : ColFacts P.S1 P.C)
    (hR : DivRows3 D P.A3 P.P0 P.ψ0 P.Ps P.ψs P.Zs P.S0 P.S1 ex.p0 P.C P.NuC P.I) : D.RRFull := by sorry
