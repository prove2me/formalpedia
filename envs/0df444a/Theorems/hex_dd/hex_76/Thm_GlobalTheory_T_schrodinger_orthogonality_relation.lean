-- Prove2me | Theorems.hex_dd.hex_76.Thm_GlobalTheory_T_schrodinger_orthogonality_relation
-- name    : GlobalTheory.T.schrodinger_orthogonality_relation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:07:14.537108+00:00
-- url     : https://prove2.me/theorems/dd76eebc-843f-544e-aed8-e154ddfb04c9
-- title:
--   T: schrodinger orthogonality relation
-- statement:
--   The T construction uses the schrodinger orthogonality relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerOrthogonalityRelationStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerOrthogonalityRelationStatement.lean#L8-L11

import Mathlib
import Definitions.hex_d2.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerOrthogonalityRelation
import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_2f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerOrthogonalityRelationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.RealWeil
open scoped SchwartzMap
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schrodinger_orthogonality_relation : ∀ (n : ℕ) (f g g' : Sch (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
    ∫ w : Fin n ⊕ Fin n → ℝ, starRingEnd ℂ (∫ t, rhoFun w ⇑g t * starRingEnd ℂ (g' t)) * rhoFun w ⇑f x =
      (∫ t, f t * starRingEnd ℂ (g t)) * g' x := by sorry
