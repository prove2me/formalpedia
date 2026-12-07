-- Prove2me | Theorems.hex_f7.hex_49.Thm_GlobalTheory_ExtCoinv_mem_augRk_of_mem_span
-- name    : GlobalTheory.ExtCoinv.mem_augRk_of_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:05:54.798178+00:00
-- url     : https://prove2.me/theorems/f74958f3-fae0-5f6d-9af9-326428ea11d0
-- title:
--   Ext Coinv: mem aug Rk of mem span
-- statement:
--   The Ext Coinv construction uses the mem aug Rk of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantLocalFunctionalUnique.lean#L166-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantLocalFunctionalUnique.lean#L166-L201

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfCartan
import Definitions.hex_41.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergLawApplyStatement
import Definitions.hex_e2.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelHeisenbergOperatorsTranslationCharStatement
import Definitions.hex_7f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSmulOfCommuteHeisenbergLinearModelSchwartzBruhStatement
import Definitions.hex_e3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalityUnitaryGroupVStatement
import Definitions.hex_90.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorIsometrySchwartzBruhatStatement
import Definitions.hex_1d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEqStatement
import Definitions.hex_a5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhatStatement
import Definitions.hex_d0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartzStatement
import Definitions.hex_56.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodingerStatement
import Definitions.hex_3a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunctionStatement
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_46.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryLiftTendstoOneStatement
import Definitions.hex_3a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCharacterOfTrivialNearOneStatement
import Definitions.hex_c7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalSphericalValue
import Definitions.hex_35.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaKernelStatement
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
import Definitions.hex_d0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenIntegrabilityFullRankOrbit
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_71.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulLeftInvariantVolGL
import Definitions.hex_33.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantLocalFunctionalUnique
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExtCoinv
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv
open GlobalTheory.SplitWeil (nabs volM volGL KO)
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL Formalism.DoubleCosetMeasures.instMeasMat
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ExtCoinv.mem_augRk_of_mem_span (n d : ℕ) (hnd : 2 * n ≤ d) (ν : kˣ →* ℂˣ)
    (hs : GlobalTheory.SmGL.IsSmoothChar ν) (hu : GlobalTheory.SmGL.IsUnitaryChar ν) (Ψ : Matrix (Fin n) (Fin d) k → ℂ)
    (hΨ : Ψ ∈ fullRk k n d)
    (hN : Ψ ∈ Submodule.span ℂ {z | ∃ g : GL (Fin n) k, ∃ Φ ∈ GlobalTheory.WeilM.SB (Matrix (Fin n) (Fin d) k), z = lact ν g Φ - Φ}) :
    Ψ ∈ augRk n d ν := by sorry
