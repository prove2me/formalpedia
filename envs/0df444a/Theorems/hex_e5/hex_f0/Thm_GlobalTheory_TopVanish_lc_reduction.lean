-- Prove2me | Theorems.hex_e5.hex_f0.Thm_GlobalTheory_TopVanish_lc_reduction
-- name    : GlobalTheory.TopVanish.lc_reduction
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:02:57.615841+00:00
-- url     : https://prove2.me/theorems/e5f09851-3d04-50ee-afe6-5cae297ffc31
-- title:
--   Top Vanish: lc reduction
-- statement:
--   The Top Vanish construction uses the lc reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VanishOfLattice.lean#L106-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VanishOfLattice.lean#L106-L123

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_89.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HomToCharacterLineEqZeroStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_22.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N (twistRep coefRep GoodO)
open GlobalTheory GlobalTheory.TopVanish

theorem GlobalTheory.TopVanish.lc_reduction {G : Type} [Group G] [TopologicalSpace G] {Qp : Type} [Field Qp] [TopologicalSpace Qp]
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]
    (hO : GoodO (Qp := Qp) LL O) (T : LocLat G Qp LL O) {lam : O} (hlam : lam ≠ 0) {N : Type} [AddCommGroup N]
    [Module O N] (q : ↥T.L.T →ₗ[O] N) (hk : KerIs lam q) (x : ↥T.L.T) :
    IsLocallyConstant fun g => q (latRep T.L g x) := by sorry
