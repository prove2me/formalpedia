-- Prove2me | Theorems.hex_eb.hex_9c.Thm_GlobalTheory_RatWeilOp_mulVec_mem_integers
-- name    : GlobalTheory.RatWeilOp.mulVec_mem_integers
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:52:55.960786+00:00
-- url     : https://prove2.me/theorems/eb9c61b3-d3fe-5254-b3c2-0ebd616a48e3
-- title:
--   Rat Weil Op: mul Vec mem integers
-- statement:
--   The Rat Weil Op construction uses the mul Vec mem integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasRationalWeilOperatorLeviBlock.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasRationalWeilOperatorLeviBlock.lean#L109-L112

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_3a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasRationalWeilOperatorLeviBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.RatWeilOp
variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.RatWeilOp.mulVec_mem_integers (v : Pl F) (M : Matrix κ κ (Fv F v))
    (hM : ∀ i j, M i j ∈ v.adicCompletionIntegers F) (x : κ → Fv F v) (hx : ∀ i, x i ∈ v.adicCompletionIntegers F) :
    ∀ i, (M *ᵥ x) i ∈ v.adicCompletionIntegers F := by sorry
