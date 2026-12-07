-- Prove2me | Theorems.hex_f6.hex_68.Thm_PositivityTheory_ThKW_SubstA_exists_actOF_ratWF
-- name    : PositivityTheory.ThKW.SubstA.exists_actOF_ratWF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:32:02.330963+00:00
-- url     : https://prove2.me/theorems/f668eec6-3bc2-517a-9f95-e875caf42be3
-- title:
--   Subst A: exists act OF rat WF
-- statement:
--   The Subst A construction uses the exists act OF rat WF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutSubstA.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutSubstA.lean#L32-L38

import Definitions.hex_bc.hex_88.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutDef
import Definitions.hex_1b.hex_ba.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SumFourEqTrace
import Definitions.hex_05.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSubstitutionThetaHeisenbergUnitary
import Definitions.hex_6c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFdPosFin
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_30.hex_8e.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutSubstA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.SubstA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}

theorem PositivityTheory.ThKW.SubstA.exists_actOF_ratWF {γ : GAF σ JS} (hγ : γ ∈ GQF σ JS) {γ' : GAF σ JT} (hγ' : γ' ∈ GQF σ JT)
    (x : Matrix (Fin nT) (Fin nS) E) : ∃ y, actOF σ JS JT γ γ' (ratWF (F := F) x) = ratWF y := by sorry
