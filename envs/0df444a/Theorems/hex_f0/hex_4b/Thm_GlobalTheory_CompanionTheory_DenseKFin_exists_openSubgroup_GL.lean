-- Prove2me | Theorems.hex_f0.hex_4b.Thm_GlobalTheory_CompanionTheory_DenseKFin_exists_openSubgroup_GL
-- name    : GlobalTheory.CompanionTheory.DenseKFin.exists_openSubgroup_GL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T21:20:32.407851+00:00
-- url     : https://prove2.me/theorems/f04bf387-5c93-56c1-881e-c9756a1a18e4
-- title:
--   Dense KFin: exists open Subgroup GL
-- statement:
--   The Dense KFin construction uses the exists open Subgroup GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFiniteVectorsDense.lean#L129-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFiniteVectorsDense.lean#L129-L185

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DenseKFiniteVectorsUnitaryGroupRep
import Definitions.hex_6b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfinite
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_3b.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFiniteVectorsDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DenseKFin
variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

theorem GlobalTheory.CompanionTheory.DenseKFin.exists_openSubgroup_GL {n : ℕ}
    (hbase : ∀ V ∈ 𝓝 (0 : A), ∃ I : AddSubgroup A, IsOpen (I : Set A) ∧ (I : Set A) ⊆ V ∧
      ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I)
    {W : Set (GL (Fin n) A)} (hW : W ∈ 𝓝 (1 : GL (Fin n) A)) :
    ∃ U : Subgroup (GL (Fin n) A), IsOpen (U : Set (GL (Fin n) A)) ∧ (U : Set (GL (Fin n) A)) ⊆ W := by sorry
