-- Prove2me | Theorems.hex_eb.hex_de.Thm_PositivityTheory_ThKW_TauSpanIdentities_piWF_actOF
-- name    : PositivityTheory.ThKW.TauSpanIdentities.piWF_actOF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:00:32.718025+00:00
-- url     : https://prove2.me/theorems/ebde1a9a-0054-5f5c-a90d-c60c43cedbf8
-- title:
--   Tau Span Identities: pi WF act OF
-- statement:
--   The Tau Span Identities construction uses the pi WF act OF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SpanInfRatF.lean#L134-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SpanInfRatF.lean#L134-L139

import Definitions.hex_bc.hex_88.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutDef
import Definitions.hex_0c.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousTheta
import Definitions.hex_dc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdCharHalfSymplecticFormRealCoordinatesStatement
import Definitions.hex_b1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHomActionRealCoordinatesEqStatement
import Definitions.hex_ad.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalvedSymplecticFormFiniteRealOrthogonalStatement
import Definitions.hex_da.hex_d3.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepC
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_ce.hex_c1.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SpanInfRatF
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
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.TauSpanIdentities
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}

theorem PositivityTheory.ThKW.TauSpanIdentities.piWF_actOF (C : Ctx σ B JS JT ξ₀ θ ι) (g : GAF σ JS) (h : GAF σ JT) (x : WOF F E nS nT) :
    piWF θ (actOF σ JS JT g h x) = mMF σ JS JT θ (g, h) *ᵥ piWF θ x := by sorry
