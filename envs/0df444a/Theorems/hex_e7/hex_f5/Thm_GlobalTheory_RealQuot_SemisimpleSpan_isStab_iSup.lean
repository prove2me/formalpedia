-- Prove2me | Theorems.hex_e7.hex_f5.Thm_GlobalTheory_RealQuot_SemisimpleSpan_isStab_iSup
-- name    : GlobalTheory.RealQuot.SemisimpleSpan.isStab_iSup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:19:29.026385+00:00
-- url     : https://prove2.me/theorems/e7f567fb-cac3-5dc8-9077-07d0acdbba64
-- title:
--   Semisimple Span: is Stab i Sup
-- statement:
--   The Semisimple Span construction uses the is Stab i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsStableComplementOfIrreducibleSpanIntertwin.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsStableComplementOfIrreducibleSpanIntertwin.lean#L19-L24

import Mathlib
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Definitions.hex_04.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsStableComplementOfIrreducibleSpanIntertwin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
noncomputable section
open GlobalTheory GlobalTheory.RealQuot GlobalTheory.RealQuot.SemisimpleSpan
open GlobalTheory.RealQuot

theorem GlobalTheory.RealQuot.SemisimpleSpan.isStab_iSup {ι κ M : Type} [AddCommGroup M] [Module ℂ M] {σ : ι → Module.End ℂ M}
    (W : κ → Submodule ℂ M) (h : ∀ k, IsStab σ (W k)) : IsStab σ (⨆ k, W k) := by sorry
