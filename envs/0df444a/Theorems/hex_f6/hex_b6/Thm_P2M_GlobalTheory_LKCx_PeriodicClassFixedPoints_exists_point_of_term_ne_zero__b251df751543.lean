-- Prove2me | Theorems.hex_f6.hex_b6.Thm_P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_exists_point_of_term_ne_zero__b251df751543
-- name    : P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_exists_point_of_term_ne_zero__b251df751543
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:42:28.923493+00:00
-- url     : https://prove2.me/theorems/f6b689af-1176-59e1-a7c8-8def4617798e
-- title:
--   P2 M Global Theory LKCx Periodic Class Fixed Points exists point of term ne zero  b251df751543: P2 M Global Theory LKCx Periodic Class Fixed Points exists point of term ne zero  b251df751543
-- statement:
--   The P2 M Global Theory LKCx Periodic Class Fixed Points exists point of term ne zero  b251df751543 construction uses the P2 M Global Theory LKCx Periodic Class Fixed Points exists point of term ne zero  b251df751543 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKottwitzClassesPerMinpolyAEqOne.lean#L75-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKottwitzClassesPerMinpolyAEqOne.lean#L75-L85

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsConjOfMinpolyEqOfSeparable
import Definitions.hex_4d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairRelated
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameElementSignAmbiguity
import Definitions.hex_f8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFixedUnitClassesCentralizerRegularStatement
import Definitions.hex_b9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPairFormRatioLocalScalarNormStatement
import Definitions.hex_7a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteKottwitzClassesPerMinpolyAEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.PeriodicClassFixedPoints
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_exists_point_of_term_ne_zero__b251df751543 {G : HTGroup p} (P : Pair G) (Kf : Subgroup G.GAf)
    (f : G.GAf → ℂ) (r : ℕ) (K : Subgroup (Gr G r)) (φ : Gr G r → ℂ) (h : P.term Kf f r K φ ≠ 0) :
    ∃ (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) P.β x t) (g : G.GAf),
      f (g⁻¹ * P.toAf x t hx P.self * g) ≠ 0 := by sorry

alias «GlobalTheory».«LKCx».«PeriodicClassFixedPoints».«exists_point_of_term_ne_zero'» := P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_exists_point_of_term_ne_zero__b251df751543
