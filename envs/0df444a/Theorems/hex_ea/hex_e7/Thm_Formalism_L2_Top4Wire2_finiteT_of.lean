-- Prove2me | Theorems.hex_ea.hex_e7.Thm_Formalism_L2_Top4Wire2_finiteT_of
-- name    : Formalism.L2.Top4Wire2.finiteT_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:13:02.585335+00:00
-- url     : https://prove2.me/theorems/eae7e73e-8c0b-505a-b30b-a7aad071c009
-- title:
--   Top4 Wire2: finite T of
-- statement:
--   The Top4 Wire2 construction uses the finite T of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/FiniteTOf.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/FiniteTOf.lean#L34-L39

import Definitions.hex_84.hex_e6.Def_Formalism_LocalToGlobal_IndefiniteRealisationChoice
import Definitions.hex_4a.hex_0c.Def_Formalism_LocalToGlobal_PtKOfReal
import Definitions.hex_8a.hex_98.Def_Formalism_LocalToGlobal_Divisibility_ArithClauseRec
import Definitions.hex_1b.hex_3b.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_GammaSizeOfParameters
import Definitions.hex_fb.hex_fb.Def_Formalism_LocalToGlobal_FiniteTOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Cx Formalism.L2.Top3 Formalism.L2.Top4 Formalism.L2.RowDataTransport Formalism.L2.DIV.Arith4S
open Formalism Formalism.L2 Formalism.L2.Top4Wire2
variable {𝒜 : FamClass} {sel : Formalism.L2.TSel 𝒜} {selS : SelS 𝒜 sel} {selP : BaseLevelCompatibleSelection 𝒜 sel} {selDH : SelDH 𝒜 sel}
  {selC : ColumnCompatibleSelection 𝒜 sel selP} {selK : SelK 𝒜 sel}

theorem Formalism.L2.Top4Wire2.finiteT_of {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts}
    {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {T : TiedDataSK ex} {P : RowSideFamily ex}
    (K : SquareIntegrableColumnsCompatible T P) : Finite P.T := by sorry
