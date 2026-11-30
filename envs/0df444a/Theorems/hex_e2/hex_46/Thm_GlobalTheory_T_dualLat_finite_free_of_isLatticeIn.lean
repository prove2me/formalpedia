-- Prove2me | Theorems.hex_e2.hex_46.Thm_GlobalTheory_T_dualLat_finite_free_of_isLatticeIn
-- name    : GlobalTheory.T.dualLat_finite_free_of_isLatticeIn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:04:36.333727+00:00
-- url     : https://prove2.me/theorems/e246f5bb-173d-4f4b-a825-54d2e4790d94
-- title:
--   T: dual Lat finite free of is Lattice In
-- statement:
--   The T construction uses the dual Lat finite free of is Lattice In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualLatFiniteFreeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualLatFiniteFreeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatFiniteFree
import Mathlib
import Definitions.hex_ee.hex_74.Def_Formalism_WachLatticeTwists_LatticeDualFibres_StatDualFibreLattice
import Definitions.hex_8a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatFiniteFreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dualLat_finite_free_of_isLatticeIn : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {V V' : Type} [AddCommGroup V] [Module O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V] [AddCommGroup V'] [Module O V'] [Module (FractionRing O) V'] [IsScalarTower O (FractionRing O) V'] (b : V →ₗ[O] V' →ₗ[O] FractionRing O) (T : Submodule O V), IsLatticeIn T → PerfectRight b → Module.Finite O (dualLat b T) ∧ Module.Free O (dualLat b T) := by sorry
