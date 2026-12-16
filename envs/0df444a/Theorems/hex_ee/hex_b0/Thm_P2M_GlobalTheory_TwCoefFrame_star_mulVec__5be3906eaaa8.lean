-- Prove2me | Theorems.hex_ee.hex_b0.Thm_P2M_GlobalTheory_TwCoefFrame_star_mulVec__5be3906eaaa8
-- name    : P2M_GlobalTheory_TwCoefFrame_star_mulVec__5be3906eaaa8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:32:25.60308+00:00
-- url     : https://prove2.me/theorems/eeb02263-8200-55e9-8e63-d07445f8f4df
-- title:
--   P2 M Global Theory Tw Coef Frame star mul Vec  5be3906eaaa8: P2 M Global Theory Tw Coef Frame star mul Vec  5be3906eaaa8
-- statement:
--   The P2 M Global Theory Tw Coef Frame star mul Vec  5be3906eaaa8 construction uses the P2 M Global Theory Tw Coef Frame star mul Vec  5be3906eaaa8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedRealFrameTwistedCoeffs.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedRealFrameTwistedCoeffs.lean#L39-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenSubHwOfSurjective
import Definitions.hex_da.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLiftCompatible
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_59.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLocalFactorStatement
import Definitions.hex_f1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartInvariantSubmoduleEquivStatement
import Definitions.hex_33.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviLiftMaximalCompact
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_bb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockSpaceStableArchimedeanMaximalCompaStatement
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
import Definitions.hex_56.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadMinorMulDiagonal
import Definitions.hex_6d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherRest
import Definitions.hex_5b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherSide
import Definitions.hex_c9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealFrameTwistedCoeffs
import Theorems.hex_4b.hex_8f.Thm_GlobalTheory_CartanRefl_herm
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_28.hex_74.Thm_P2M_GlobalTheory_SkewPlane_star_mulVec__ecf13d19f9b6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.TwCoefFrame
open Matrix Formalism.BasicNotions.TH GlobalTheory.TwCoef GlobalTheory.RealLift GlobalTheory.RealLift.OneParam
open GlobalTheory.ThK.RealK (herm)
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem P2M_GlobalTheory_TwCoefFrame_star_mulVec__5be3906eaaa8 (A : Matrix m n ℂ) (u : n → ℂ) : star (A *ᵥ u) = A.map star *ᵥ star u := by sorry

alias «GlobalTheory».«TwCoefFrame».«star_mulVec'» := P2M_GlobalTheory_TwCoefFrame_star_mulVec__5be3906eaaa8
