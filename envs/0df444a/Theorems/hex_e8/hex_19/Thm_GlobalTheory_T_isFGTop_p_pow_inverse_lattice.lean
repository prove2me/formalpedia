-- Prove2me | Theorems.hex_e8.hex_19.Thm_GlobalTheory_T_isFGTop_p_pow_inverse_lattice
-- name    : GlobalTheory.T.isFGTop_p_pow_inverse_lattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:58:28.86554+00:00
-- url     : https://prove2.me/theorems/e819ff0d-a757-5a9d-aa21-c4d788a95c3d
-- title:
--   T: is FGTop p pow inverse lattice
-- statement:
--   The T construction uses the is FGTop p pow inverse lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFGTopPPowInverseLatticeStatement.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFGTopPPowInverseLatticeStatement.lean#L8-L13

import Mathlib
import Definitions.hex_d1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFGTopPPowInverseLattice
import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_4e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFGTopPPowInverseLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
open Formalism.NG (KO)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isFGTop_p_pow_inverse_lattice : ∀ {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
    [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)],
    PadicCoeff p O → FracTop O → ∀ n : ℕ,
    IsFGTop O ((1 : Submodule O (FractionRing O)).comap (LinearMap.lsmul O _ ((p : O) ^ n))) := by sorry
