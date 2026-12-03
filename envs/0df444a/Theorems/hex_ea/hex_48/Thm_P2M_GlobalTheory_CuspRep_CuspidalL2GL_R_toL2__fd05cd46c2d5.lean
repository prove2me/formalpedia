-- Prove2me | Theorems.hex_ea.hex_48.Thm_P2M_GlobalTheory_CuspRep_CuspidalL2GL_R_toL2__fd05cd46c2d5
-- name    : P2M_GlobalTheory_CuspRep_CuspidalL2GL_R_toL2__fd05cd46c2d5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T07:55:09.700279+00:00
-- url     : https://prove2.me/theorems/ea48321c-e11b-5530-9651-cbcd1573a87d
-- title:
--   P2 M Global Theory Cusp Rep Cuspidal L2 GL R to L2  fd05cd46c2d5: P2 M Global Theory Cusp Rep Cuspidal L2 GL R to L2  fd05cd46c2d5
-- statement:
--   The P2 M Global Theory Cusp Rep Cuspidal L2 GL R to L2  fd05cd46c2d5 construction uses the P2 M Global Theory Cusp Rep Cuspidal L2 GL R to L2  fd05cd46c2d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/T2SpaceAdelicGeneralLinearGroupNumberField.lean#L370-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/T2SpaceAdelicGeneralLinearGroupNumberField.lean#L370-L371

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.OpTrace GlobalTheory.IdeleCovolume GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (μ : Measure (GA E a))
variable {μ} {φ : GA E a → ℂ} {V : Submodule ℂ (Sm E a)} {F : L2 (latticeGL E a) μ}
variable [μ.IsHaarMeasure]
variable [μ.IsMulRightInvariant]

theorem P2M_GlobalTheory_CuspRep_CuspidalL2GL_R_toL2__fd05cd46c2d5 (h : ∀ φ ∈ V, MemL2Quotient (latticeGL E a) μ φ.1) {g : GA E a} (φ : V) (hg : rt E a g φ.1 ∈ V) :
    R (latticeGL E a) μ g (toL2ₗ μ V h φ) = toL2ₗ μ V h ⟨_, hg⟩ := by sorry

alias «GlobalTheory».«CuspRep».«CuspidalL2GL».«R_toL2ₗ» := P2M_GlobalTheory_CuspRep_CuspidalL2GL_R_toL2__fd05cd46c2d5
