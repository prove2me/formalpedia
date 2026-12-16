-- Prove2me | Theorems.hex_e8.hex_ab.Thm_GlobalTheory_LocAsm_prodRel_map
-- name    : GlobalTheory.LocAsm.prodRel_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:27:16.055899+00:00
-- url     : https://prove2.me/theorems/e8ab32a0-c28f-555f-81cc-a000e8ef03b1
-- title:
--   Loc Asm: prod Rel map
-- statement:
--   The Loc Asm construction uses the prod Rel map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldedProductFunctionEqOfLocalIdentity.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldedProductFunctionEqOfLocalIdentity.lean#L23-L44

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceAtIff
import Definitions.hex_cf.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFlipStageIsTensorPlaceDepth
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFlatIntegrand
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentSumOverFinitePlacesUnique
import Definitions.hex_e6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealLineOfPeriodsOnLine
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_05.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinsetFunctionsRecoveredFromValues
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsThetaFunOOfThetaAt
import Definitions.hex_7b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldedProductFunctionEqOfLocalIdentity
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
open GlobalTheory.FlipRun
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.LocAsm

theorem GlobalTheory.LocAsm.prodRel_map {ι I : Type} [Fintype ι] {X Y : ι → Type} (S : Finset I) (x : I → ℂ) (g : I → ∀ l, X l → ℂ)
    (T : ∀ l, (X l → ℂ) →ₗ[ℂ] (Y l → ℂ)) (h : ∀ z : ∀ l, X l, ∑ i ∈ S, x i * ∏ l, g i l (z l) = 0) (y : ∀ l, Y l) :
    ∑ i ∈ S, x i * ∏ l, T l (g i l) (y l) = 0 := by sorry
