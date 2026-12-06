-- Prove2me | Theorems.hex_f2.hex_0f.Thm_GlobalTheory_LeviFubini_IntPts_mem_intMat_iff
-- name    : GlobalTheory.LeviFubini.IntPts.mem_intMat_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:03:04.76341+00:00
-- url     : https://prove2.me/theorems/f20ff871-5806-57ee-b893-456fe433d032
-- title:
--   Int Pts: mem int Mat iff
-- statement:
--   The Int Pts construction uses the mem int Mat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalCompactParabolicUnipotentEq.lean#L51-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalCompactParabolicUnipotentEq.lean#L51-L72

import Mathlib
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportTwistedConstantTermSplitPlace
import Definitions.hex_af.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactParabolicUnipotentEq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LeviFubini GlobalTheory.LeviFubini.IntPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.LeviFubini.IntPts.mem_intMat_iff {a b : ℕ} (w : Pl E) (X : Multiplicative (Matrix (Fin a) (Fin b) (w.adicCompletion E))) :
    X ∈ intMat a b w ↔ ∀ i j, Multiplicative.toAdd X i j ∈ Ov E w := by sorry
