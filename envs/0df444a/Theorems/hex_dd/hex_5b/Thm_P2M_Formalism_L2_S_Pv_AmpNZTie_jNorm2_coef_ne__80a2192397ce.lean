-- Prove2me | Theorems.hex_dd.hex_5b.Thm_P2M_Formalism_L2_S_Pv_AmpNZTie_jNorm2_coef_ne__80a2192397ce
-- name    : P2M_Formalism_L2_S_Pv_AmpNZTie_jNorm2_coef_ne__80a2192397ce
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:18:41.198726+00:00
-- url     : https://prove2.me/theorems/dd5b1398-04f0-5210-9419-06b49884f41b
-- title:
--   P2 M Formalism L2 S Pv Amp NZTie j Norm2 coef ne  80a2192397ce: P2 M Formalism L2 S Pv Amp NZTie j Norm2 coef ne  80a2192397ce
-- statement:
--   The P2 M Formalism L2 S Pv Amp NZTie j Norm2 coef ne  80a2192397ce construction uses the P2 M Formalism L2 S Pv Amp NZTie j Norm2 coef ne  80a2192397ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/AmpNZTie.lean#L500-L514
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/AmpNZTie.lean#L500-L514

import Definitions.hex_0f.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BetaCut
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
import Definitions.hex_f0.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameBlockSums
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_4b.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpBig
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Definitions.hex_c8.hex_8d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfUnfold
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_57.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZTie
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.AmpNZTie
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.MainNotions.S.Pv.Frames Formalism.MainNotions.S.Pv.LemmaJ
variable {k r : ℕ}

theorem P2M_Formalism_L2_S_Pv_AmpNZTie_jNorm2_coef_ne__80a2192397ce {k r : ℕ} (hk2 : 2 ≤ k) (L : LocBessel k r)
    (ka : ℝ) (hka : 0 < ka) (hc : L.c = ((2 * ka : ℝ) : ℂ)) (hκ0 : L.κN ≠ 0) (hκT : L.κN ≠ ⊤)
    (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hsec : IsSection k r L.z L.z' μsec)
    (h : ℝ) (hgap : GapAtLeast L.ε L.lam h) (hok : Formalism.FourierDecayAlt.ThreeDimData.GapOK k r h)
    (v v' : L.Hs) (hv : v ∈ PI.UpqRep.smoothVecs (k := k) (r := r) L.σ)
    (hv' : v' ∈ PI.UpqRep.smoothVecs (k := k) (r := r) L.σ)
    (l : L.Wp) (l' : L.Wq) (ξ : L.Wp) (ξ' : L.Wq)
    (hbe : Formalism.FourierDecayAlt.ThreeDimData.be L.z L.c L.π L.σ L.μW L.μN v v = (innerSL ℂ l).smulRight l)
    (hbe' : Formalism.FourierDecayAlt.ThreeDimData.be L.z' L.c L.π' L.σ L.μW' L.μN v' v' = (innerSL ℂ l').smulRight l')
    (hl : ⟪l, ξ⟫_ℂ ≠ 0) (hl' : ⟪ξ', l'⟫_ℂ ≠ 0)
    (hCI : Formalism.MainNotions.S.Pv.BetaCut.CoefInCC) (hBI : Formalism.MainNotions.S.Pv.BetaCut.BetaInfCoefNZ) :
    jNorm2 L (Formalism.MainNotions.S.Pv.AmpDD.coefF L v v' ξ ξ') μsec ≠ 0 := by sorry

alias «Formalism».«L2».«S».«Pv».«AmpNZTie».«jNorm2_coef_ne'» := P2M_Formalism_L2_S_Pv_AmpNZTie_jNorm2_coef_ne__80a2192397ce
