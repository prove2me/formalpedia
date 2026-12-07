-- Prove2me | Theorems.hex_ff.hex_e7.Thm_PositivityTheory_ThKEnd_Orth_omB_right
-- name    : PositivityTheory.ThKEnd.Orth.omB_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:42:26.349705+00:00
-- url     : https://prove2.me/theorems/ffe76d8b-b237-51c3-83b2-35969a1dd8d0
-- title:
--   Orth: om B right
-- statement:
--   The Orth construction uses the om B right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/ActsOfReads.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/ActsOfReads.lean#L73-L75

import Definitions.hex_a4.hex_c8.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstLoc
import Definitions.hex_4d.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_IndicatorMem
import Definitions.hex_82.hex_1b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfActs
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_dc.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_ActsOfReads
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open GlobalTheory.SplitFlip PositivityTheory.KCo
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n n' d : ℕ}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.ThKEnd.Orth.omB_right (ν α : kˣ →* ℂˣ) (h : GL (Fin d) k) (Φ : Matrix (Fin n) (Fin d) k → ℂ) :
    omB ν α 1 h Φ = ((α (gdet h) : ℂ) * apow (gdet h) ((n : ℂ) / 2)) • fun Y => Φ (Y * h.1) := by sorry
