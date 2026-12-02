-- Prove2me | Theorems.hex_f6.hex_ae.Thm_GlobalTheory_EtC_CechRep_exists_pow
-- name    : GlobalTheory.EtC.CechRep.exists_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:25:01.264152+00:00
-- url     : https://prove2.me/theorems/f6aefed4-5c9f-5c99-9d47-39153c6918cb
-- title:
--   Cech Rep: exists pow
-- statement:
--   The Cech Rep construction uses the exists pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechLevelRepresentable.lean#L14-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechLevelRepresentable.lean#L14-L49

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_b2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechLevelRepresentable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CechRep
variable {V W : Scheme.{0}} (f : V ⟶ W)

theorem GlobalTheory.EtC.CechRep.exists_pow (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    (hf : P f) (n : ℕ) : ∃ (Z : Scheme.{0}) (p : Fin (n + 1) → (Z ⟶ V)), IsPow f n Z p ∧ P (p 0) := by sorry
