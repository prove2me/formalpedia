-- Prove2me | Theorems.hex_f9.hex_bc.Thm_GlobalTheory_SBSpan_finprod_locInd
-- name    : GlobalTheory.SBSpan.finprod_locInd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:44:28.431415+00:00
-- url     : https://prove2.me/theorems/f9bca1fb-ce42-5b31-bffc-d810f6599898
-- title:
--   SBSpan: finprod loc Ind
-- statement:
--   The SBSpan construction uses the finprod loc Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu.lean#L185-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu.lean#L185-L205

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SBSpan
variable {F : Type} [Field F] [NumberField F]
open Classical

theorem GlobalTheory.SBSpan.finprod_locInd {B : ∀ v : Pl F, AddSubgroup (Fv F v)} (hB : IsBox B) {κ : Type} [Finite κ]
    (r y : κ → Af F) : ∏ᶠ v, locInd B r v (fun i => evalV F v (y i)) =
      if ∀ i v, evalV F v (y i) - evalV F v (r i) ∈ B v then 1 else 0 := by sorry
