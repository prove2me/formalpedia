-- Prove2me | Theorems.hex_f4.hex_09.Thm_GlobalTheory_Ord2_GwIneq_mem_ordZ
-- name    : GlobalTheory.Ord2.GwIneq.mem_ordZ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:39:30.857486+00:00
-- url     : https://prove2.me/theorems/f409e5ed-3924-5df6-a092-8ad29cad191b
-- title:
--   Gw Ineq: mem ord Z
-- statement:
--   The Gw Ineq construction uses the mem ord Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousMatQApply.lean#L229-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousMatQApply.lean#L229-L231

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
variable [IsAlgClosure ℚ Ω]

theorem GlobalTheory.Ord2.GwIneq.mem_ordZ {c : Coef l} {n : ℕ} {W : R2 Ω l} {hint : ∀ s i j, mat W s i j ∈ c.O} {B : ValuationSubring Ω}
    (f : Dec (F := ℚ) B → Mn c n) :
    f ∈ ordZ c n W hint B ↔ ∃ x : Qn c n, ∀ s : Dec (F := ℚ) B, f s 1 = matQ c n W hint s 1 1 * x - x := by sorry
