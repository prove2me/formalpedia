-- Prove2me | Theorems.hex_fa.hex_06.Thm_GlobalTheory_SeriesSupportTest_not_admissible_with_ambient_top
-- name    : GlobalTheory.SeriesSupportTest.not_admissible_with_ambient_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:00:03.175135+00:00
-- url     : https://prove2.me/theorems/fa06284e-87ab-5072-b260-1fe5d7acb15e
-- title:
--   Series Support Test: not admissible with ambient top
-- statement:
--   The Series Support Test construction uses the not admissible with ambient top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/NotAdmissibleWithAmbientTop.lean#L458-L467
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/NotAdmissibleWithAmbientTop.lean#L458-L467

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotFiniteIntegralClosure
import Definitions.hex_b9.hex_97.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotAdmissibleWithAmbientTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeriesSupportTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial

theorem GlobalTheory.SeriesSupportTest.not_admissible_with_ambient_top (D : D7) (μ) (F : D.what₂.Amb μ) (h0 : F ≠ 0) (σ σ' : D.ntypes.Par)
    (k : Fin 2) (v : D.nd.PlG k)
    (hne : dualLab D k (D.ntypes.labPar k σ v) ≠ dualLab D k (D.ntypes.labPar k σ' v)) :
    ¬ adm3 (GlobalTheory.GoodProjectorTest.withAmb D fun _ _ => ⊤) := by sorry
