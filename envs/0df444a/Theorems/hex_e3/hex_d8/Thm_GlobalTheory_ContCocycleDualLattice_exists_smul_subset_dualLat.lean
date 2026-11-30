-- Prove2me | Theorems.hex_e3.hex_d8.Thm_GlobalTheory_ContCocycleDualLattice_exists_smul_subset_dualLat
-- name    : GlobalTheory.ContCocycleDualLattice.exists_smul_subset_dualLat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:39:44.304615+00:00
-- url     : https://prove2.me/theorems/e3d8fdad-b4c7-48bd-aec4-c5122aa43fed
-- title:
--   Cont Cocycle Dual Lattice: exists smul subset dual Lat
-- statement:
--   The Cont Cocycle Dual Lattice construction uses the exists smul subset dual Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanOfLocalCohomologyShape.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanOfLocalCohomologyShape.lean#L60-L70

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_11.hex_81.Def_Formalism_GaloisCohomology_StatementLoc
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_46.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanOfLocalCohomologyShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open GlobalTheory GlobalTheory.ContCocycleDualLattice
universe u
variable {O G VT VT' : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
    [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
    [Group G] [TopologicalSpace G]
    [AddCommGroup VT] [Module O VT] [TopologicalSpace VT] [IsTopologicalAddGroup VT]
    [ContinuousSMul O VT]
    [AddCommGroup VT'] [Module O VT'] [TopologicalSpace VT'] [IsTopologicalAddGroup VT']
    [ContinuousSMul O VT'] (D : LatData O G VT VT')

theorem GlobalTheory.ContCocycleDualLattice.exists_smul_subset_dualLat (hO : IsOpen (Set.range (algebraMap O (FractionRing O))))
    (hT : D.T.FG) {S : Set VT'} (hS : IsCompact S) : ∃ c : O, c ≠ 0 ∧ ∀ f ∈ S, c • f ∈ D.T' := by sorry
