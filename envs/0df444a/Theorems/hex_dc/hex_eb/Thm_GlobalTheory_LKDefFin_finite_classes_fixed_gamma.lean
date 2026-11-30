-- Prove2me | Theorems.hex_dc.hex_eb.Thm_GlobalTheory_LKDefFin_finite_classes_fixed_gamma
-- name    : GlobalTheory.LKDefFin.finite_classes_fixed_gamma
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:56:56.768655+00:00
-- url     : https://prove2.me/theorems/dcebbfec-3af8-57b2-a945-812365bc3f1e
-- title:
--   LKDef Fin: finite classes fixed gamma
-- statement:
--   The LKDef Fin construction uses the finite classes fixed gamma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDefinitePairClassesFixedMinpolyDegreeOne.lean#L277-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDefinitePairClassesFixedMinpolyDegreeOne.lean#L277-L287

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_d8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkolemNoetherConjugacy
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
import Definitions.hex_4d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairRelated
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicConjugateOfTrivialisation
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumberFieldInvolutionSimilitudeCentralizerStatement
import Definitions.hex_0b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefinitePairsRatioLocallyRationalTimesNormStatement
import Definitions.hex_00.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDefinitePairClassesFixedMinpolyDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LKDefFin
open GlobalTheory.LKDef
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}

theorem GlobalTheory.LKDefFin.finite_classes_fixed_gamma (L : G.Level) (f : G.GAf → ℂ)
    (hT : IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f) (γ₀ : G.Cˣ)
    (hirr : Irreducible (minpoly G.F (γ₀ : G.C))) (c₀ : ℚˣ) :
    {q : DCls G | ∃ P : DPair G, (Quot.mk DPair.Rel P : DCls G) = q ∧ P.γ = γ₀ ∧ P.c = c₀ ∧
      ∃ (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) P.β x t) (g : G.GAf),
        f (g⁻¹ * P.toAf x t hx P.self * g) ≠ 0}.Finite := by sorry
