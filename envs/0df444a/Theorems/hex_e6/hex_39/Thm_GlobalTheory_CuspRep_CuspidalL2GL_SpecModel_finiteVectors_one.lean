-- Prove2me | Theorems.hex_e6.hex_39.Thm_GlobalTheory_CuspRep_CuspidalL2GL_SpecModel_finiteVectors_one
-- name    : GlobalTheory.CuspRep.CuspidalL2GL.SpecModel.finiteVectors_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:16:31.993354+00:00
-- url     : https://prove2.me/theorems/e639eeb7-636d-58e4-a67a-c4064c69d51f
-- title:
--   Spec Model: finite Vectors one
-- statement:
--   The Spec Model construction uses the finite Vectors one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/NotIsFinitePartOfBot.lean#L27-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/NotIsFinitePartOfBot.lean#L27-L96

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.IdeleCovolume
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspRep.CuspidalL2GL.SpecModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.CuspRep.CuspidalL2GL.SpecModel.finiteVectors_one (μ : Measure (GA E 1)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (H : Submodule ℂ (L2 (latticeGL E 1) μ)) (hH : H ≤ L2cusp μ) (hi : IsIrredSubrep (R (latticeGL E 1) μ) H) :
    ∃ ν : HChar E, IsFinitePartOf μ ((CuspSub.triv E le_rfl).twist ν) H := by sorry
