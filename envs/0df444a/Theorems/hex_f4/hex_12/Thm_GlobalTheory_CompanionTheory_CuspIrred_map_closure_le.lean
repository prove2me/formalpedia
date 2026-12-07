-- Prove2me | Theorems.hex_f4.hex_12.Thm_GlobalTheory_CompanionTheory_CuspIrred_map_closure_le
-- name    : GlobalTheory.CompanionTheory.CuspIrred.map_closure_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:50:57.038431+00:00
-- url     : https://prove2.me/theorems/f4127849-41b9-5aad-8146-abe9423cf970
-- title:
--   Cusp Irred: map closure le
-- statement:
--   The Cusp Irred construction uses the map closure le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleSmoothModuleUnique.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleSmoothModuleUnique.lean#L23-L29

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_1e.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnalyticOrthogonalVanishingStatement
import Definitions.hex_90.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L2InnerDerivativeTranslateStatement
import Definitions.hex_9f.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubgroupOneParameterClosedEqTopStatement
import Definitions.hex_89.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2MemStatement
import Definitions.hex_63.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiePowerL2FactorialBoundStatement
import Definitions.hex_ef.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSmoothModuleUnique
import Theorems.hex_d0.hex_d2.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspIrred
open scoped InnerProductSpace
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem GlobalTheory.CompanionTheory.CuspIrred.map_closure_le {C S : Submodule ℂ (L2 (latticeGL E a) μ)} (hC : C = S.topologicalClosure)
    (T : L2 (latticeGL E a) μ →L[ℂ] L2 (latticeGL E a) μ) (h : ∀ F ∈ S, T F ∈ C) {v : L2 (latticeGL E a) μ}
    (hv : v ∈ C) : T v ∈ C := by sorry
