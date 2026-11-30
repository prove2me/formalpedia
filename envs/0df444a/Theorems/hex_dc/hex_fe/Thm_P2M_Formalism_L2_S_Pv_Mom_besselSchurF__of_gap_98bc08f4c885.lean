-- Prove2me | Theorems.hex_dc.hex_fe.Thm_P2M_Formalism_L2_S_Pv_Mom_besselSchurF__of_gap_98bc08f4c885
-- name    : P2M_Formalism_L2_S_Pv_Mom_besselSchurF__of_gap_98bc08f4c885
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:56:52.82322+00:00
-- url     : https://prove2.me/theorems/dcfee6d9-70b3-51e3-b830-66a00dfd7c3d
-- title:
--   P2 M Formalism L2 S Pv Mom bessel Schur F  of gap 98bc08f4c885: P2 M Formalism L2 S Pv Mom bessel Schur F  of gap 98bc08f4c885
-- statement:
--   The P2 M Formalism L2 S Pv Mom bessel Schur F  of gap 98bc08f4c885 construction uses the P2 M Formalism L2 S Pv Mom bessel Schur F  of gap 98bc08f4c885 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchurG.lean#L181-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchurG.lean#L181-L187

import Definitions.hex_d2.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomFinal
import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_d5.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchur
import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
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

theorem P2M_Formalism_L2_S_Pv_Mom_besselSchurF__of_gap_98bc08f4c885 (hI : Formalism.FourierDecayAlt.ThreeDimData.Inputs) (hAt : Formalism.FourierDecayAlt.ThreeDimData.AtFormAdmOne)
    (hBP : Formalism.L2.SG.BesselSplit.BesselBranching) (hPC : Formalism.L2.SG.BesselSplit.PeriodCont)
    (hSI : Formalism.L2.SG.BesselSplit.SmoothIrred)
    {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 : ℝ) (hT : ParamTieGF Fm Cg cb Cu cT CT C0) :
    Formalism.MainNotions.S.Pv.Mom.BesselSchurF' Fm Cg cb Cu cT CT C0 := by sorry

alias «Formalism».«L2».«S».«Pv».«Mom».«besselSchurF'_of_gap» := P2M_Formalism_L2_S_Pv_Mom_besselSchurF__of_gap_98bc08f4c885
