-- Prove2me | Theorems.hex_fd.hex_55.Thm_GlobalTheory_T_rational_unitary_countable_discrete
-- name    : GlobalTheory.T.rational_unitary_countable_discrete
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:32:59.390325+00:00
-- url     : https://prove2.me/theorems/fd55e60f-5da4-58b9-bc44-b34ae6c7d83e
-- title:
--   T: rational unitary countable discrete
-- statement:
--   The T construction uses the rational unitary countable discrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnitaryCountableDiscreteStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnitaryCountableDiscreteStatement.lean#L10-L11

import Mathlib
import Definitions.hex_9c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryCountableDiscrete
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_ce.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryCountableDiscreteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rational_unitary_countable_discrete : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), Countable (ratU σ J) ∧ DiscreteTopology (ratU σ J) := by sorry
