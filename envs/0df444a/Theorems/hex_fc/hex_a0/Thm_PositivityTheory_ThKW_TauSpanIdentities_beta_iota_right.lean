-- Prove2me | Theorems.hex_fc.hex_a0.Thm_PositivityTheory_ThKW_TauSpanIdentities_beta_iota_right
-- name    : PositivityTheory.ThKW.TauSpanIdentities.beta_iota_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:00:42.005175+00:00
-- url     : https://prove2.me/theorems/fca0b22a-d868-56c9-a95b-48ca49c3285e
-- title:
--   Tau Span Identities: beta iota right
-- statement:
--   The Tau Span Identities construction uses the beta iota right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SpanInfRatF.lean#L96-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SpanInfRatF.lean#L96-L107

import Definitions.hex_bc.hex_88.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutDef
import Definitions.hex_0c.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousTheta
import Definitions.hex_dc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdCharHalfSymplecticFormRealCoordinatesStatement
import Definitions.hex_b1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHomActionRealCoordinatesEqStatement
import Definitions.hex_ad.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalvedSymplecticFormFiniteRealOrthogonalStatement
import Definitions.hex_da.hex_d3.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepC
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_ce.hex_c1.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SpanInfRatF
import Theorems.hex_ca.hex_79.Thm_GlobalTheory_RatTrace_beta_iota_right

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

theorem PositivityTheory.ThKW.TauSpanIdentities.beta_iota_right (C : Ctx σ B JS JT ξ₀ θ ι) (x : WOF F E nS nT) (v : IxF F nS nT → ℂ) :
    B.ψ (symplOHF σ JS JT ξ₀ x (iotaVF ι v)) =
      Complex.exp (-(Real.pi * Complex.I) * (omV (HMF JS JT ξ₀ (tauB B)) (piWF θ x) v : ℝ)) := by sorry
