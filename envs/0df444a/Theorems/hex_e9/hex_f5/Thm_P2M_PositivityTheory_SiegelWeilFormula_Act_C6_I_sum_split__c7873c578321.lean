-- Prove2me | Theorems.hex_e9.hex_f5.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C6_I_sum_split__c7873c578321
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_C6_I_sum_split__c7873c578321
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:18:03.285217+00:00
-- url     : https://prove2.me/theorems/e9f5bab9-bce1-5426-8cae-a07e472bf993
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act C6 I sum split  c7873c578321: P2 M Positivity Theory Siegel Weil Formula Act C6 I sum split  c7873c578321
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act C6 I sum split  c7873c578321 construction uses the P2 M Positivity Theory Siegel Weil Formula Act C6 I sum split  c7873c578321 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/InFrameW1EmSEqOne.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/InFrameW1EmSEqOne.lean#L23-L29

import Definitions.hex_02.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_PartialDerivativeAlgebra
import Definitions.hex_42.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_InFrameW1EmSEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory.SiegelWeilFormula.Act.C4 PositivityTheory.SiegelWeilFormula.Act.C5
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C6
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} {L : LD d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
open PositivityTheory.SiegelWeilFormula.Act.C6.I
variable (L)

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_C6_I_sum_split__c7873c578321 {M : Type} [AddCommMonoid M] (f : Fin d.n → M) : ∑ i, f i = f L.i₀ + ∑ k, f (L.em k) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«C6».«I».«sum_split'» := P2M_PositivityTheory_SiegelWeilFormula_Act_C6_I_sum_split__c7873c578321
