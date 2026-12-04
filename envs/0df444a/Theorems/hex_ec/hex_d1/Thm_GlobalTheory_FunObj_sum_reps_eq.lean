-- Prove2me | Theorems.hex_ec.hex_d1.Thm_GlobalTheory_FunObj_sum_reps_eq
-- name    : GlobalTheory.FunObj.sum_reps_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:19:25.164949+00:00
-- url     : https://prove2.me/theorems/ecd149f8-2815-5cba-8918-66bb77b0dd4e
-- title:
--   Fun Obj: sum reps eq
-- statement:
--   The Fun Obj construction uses the sum reps eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumOKEx.lean#L316-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumOKEx.lean#L316-L370

import Mathlib
import Definitions.hex_5f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSBArgs
import Definitions.hex_92.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridMovedTensorBoundedSupportLocallyConstantStatement
import Definitions.hex_64.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorDependsBelowAndSmallTranslationInvariaStatement
import Definitions.hex_e0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorSupportBoundedByUniformizerPowStatement
import Definitions.hex_d9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorVanishesUnlessLastRowBoundedStatement
import Definitions.hex_de.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetCosetRepsBoundedHalfPointsStatement
import Definitions.hex_ef.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorSmallCosetHalfIsSchwartzBruhatStatement
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : ι → Type} [∀ j, AddCommGroup (A j)]
  {B : κ → Type} [∀ i, AddCommGroup (B i)]
open Classical

theorem GlobalTheory.FunObj.sum_reps_eq (SA : ∀ j, A j → Prop) (SB : ∀ i, B i → Prop) (BA : ∀ j, A j → Prop) (BB : ∀ i, B i → Prop)
    (hSA : ∀ j a b, SA j a → SA j b → SA j (a - b)) (hSB : ∀ i a b, SB i a → SB i b → SB i (a - b))
    (R : ∀ j, Finset (A j)) (R' : ∀ i, Finset (B i))
    (hR2 : ∀ j x, BA j x → ∃ r ∈ R j, SA j (x - r)) (hR2' : ∀ i y, BB i y → ∃ r ∈ R' i, SB i (y - r))
    (hR3 : ∀ j, ∀ r ∈ R j, ∀ r' ∈ R j, SA j (r - r') → r = r') (hR3' : ∀ i, ∀ r ∈ R' i, ∀ r' ∈ R' i, SB i (r - r') → r = r')
    (F : (∀ j, A j) → (∀ i, B i) → ℂ)
    (hper : ∀ x y a b, (∀ j, SA j (a j)) → (∀ i, SB i (b i)) → F (x + a) (y + b) = F x y) (x : ∀ j, A j) (y : ∀ i, B i)
    (hsupp : F x y ≠ 0 → (∀ j, BA j (x j)) ∧ ∀ i, BB i (y i)) :
    ∑ q : (∀ j, R j) × (∀ i, R' i), F (fun j => (q.1 j).1) (fun i => (q.2 i).1) *
      (∏ j, if SA j (x j - (q.1 j).1) then (1 : ℂ) else 0) * (∏ i, if SB i (y i - (q.2 i).1) then (1 : ℂ) else 0) =
      F x y := by sorry
