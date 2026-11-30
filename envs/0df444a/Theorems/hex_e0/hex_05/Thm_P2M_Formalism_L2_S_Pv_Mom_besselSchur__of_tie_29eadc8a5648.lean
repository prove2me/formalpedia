-- Prove2me | Theorems.hex_e0.hex_05.Thm_P2M_Formalism_L2_S_Pv_Mom_besselSchur__of_tie_29eadc8a5648
-- name    : P2M_Formalism_L2_S_Pv_Mom_besselSchur__of_tie_29eadc8a5648
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:56:49.951594+00:00
-- url     : https://prove2.me/theorems/e0052cc6-b471-553a-b76f-0ed11e761b3d
-- title:
--   P2 M Formalism L2 S Pv Mom bessel Schur  of tie 29eadc8a5648: P2 M Formalism L2 S Pv Mom bessel Schur  of tie 29eadc8a5648
-- statement:
--   The P2 M Formalism L2 S Pv Mom bessel Schur  of tie 29eadc8a5648 construction uses the P2 M Formalism L2 S Pv Mom bessel Schur  of tie 29eadc8a5648 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchur.lean#L46-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchur.lean#L46-L173

import Definitions.hex_d2.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomFinal
import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_5b.hex_54.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_BesselNVGClosed
import Definitions.hex_9b.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomNorm
import Definitions.hex_d5.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchur
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.CayleySignature
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.L2.SG.LitS.PfNVG.BesselNVG]

theorem P2M_Formalism_L2_S_Pv_Mom_besselSchur__of_tie_29eadc8a5648 (hI : Formalism.FourierDecayAlt.ThreeDimData.Inputs) (hAt : Formalism.FourierDecayAlt.ThreeDimData.AtFormAdmOne)
    (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn : ℝ)
    (hT : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 → ParamTie D Cn) :
    Formalism.MainNotions.S.Pv.Mom.BesselSchur' D large₂ C' Cl Cg cb Cu cT CT C0 Cn := by sorry

alias «Formalism».«L2».«S».«Pv».«Mom».«besselSchur'_of_tie» := P2M_Formalism_L2_S_Pv_Mom_besselSchur__of_tie_29eadc8a5648
