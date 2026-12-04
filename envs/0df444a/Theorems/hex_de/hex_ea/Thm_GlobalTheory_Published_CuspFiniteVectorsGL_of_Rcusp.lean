-- Prove2me | Theorems.hex_de.hex_ea.Thm_GlobalTheory_Published_CuspFiniteVectorsGL_of_Rcusp
-- name    : GlobalTheory.Published.CuspFiniteVectorsGL.of_Rcusp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:31:09.37113+00:00
-- url     : https://prove2.me/theorems/deea6324-210c-5ef6-a26f-76250a6797e6
-- title:
--   Cusp Finite Vectors GL: of Rcusp
-- statement:
--   The Cusp Finite Vectors GL construction uses the of Rcusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/CuspDiscreteDecompositionGL.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/CuspDiscreteDecompositionGL.lean#L121-L124

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.Published
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.Published.CuspFiniteVectorsGL.of_Rcusp (h : CuspFiniteVectorsGL) {μ : Measure (GA E a)} [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {W : Submodule ℂ (L2cusp μ)} (hW : IsIrredSubrep (Rcusp μ) W) :
    ∃ π : CuspSub E a, IsFinitePartOf μ π (W.map (L2cusp μ).subtype) := by sorry
