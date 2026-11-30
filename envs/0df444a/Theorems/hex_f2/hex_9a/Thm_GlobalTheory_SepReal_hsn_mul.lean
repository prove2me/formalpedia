-- Prove2me | Theorems.hex_f2.hex_9a.Thm_GlobalTheory_SepReal_hsn_mul
-- name    : GlobalTheory.SepReal.hsn_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:53:08.431842+00:00
-- url     : https://prove2.me/theorems/f29a5674-01cd-5a00-9b51-9117d2934c71
-- title:
--   Sep Real: hsn mul
-- statement:
--   The Sep Real construction uses the hsn mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryStabiliserEmbeddingNormLaws.lean#L228-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryStabiliserEmbeddingNormLaws.lean#L228-L230

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal
variable {n : ℕ}
variable (e : Option (Fin n) ≃ Fin (n + 1))

theorem GlobalTheory.SepReal.hsn_mul {m : ℕ} (g g' : Mat m) : hsn (g * g') ≤ hsn g * hsn g' := by sorry
