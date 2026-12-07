-- Prove2me | Theorems.hex_dc.hex_3b.Thm_P2M_GlobalTheory_BSP_mk_tr_eq_smul___tr_b17c013fef4b
-- name    : P2M_GlobalTheory_BSP_mk_tr_eq_smul___tr_b17c013fef4b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:41:31.879043+00:00
-- url     : https://prove2.me/theorems/dc3bf519-93ae-576c-ab40-5288647be2fb
-- title:
--   P2 M Global Theory BSP mk tr eq smul   tr b17c013fef4b: P2 M Global Theory BSP mk tr eq smul   tr b17c013fef4b
-- statement:
--   The P2 M Global Theory BSP mk tr eq smul   tr b17c013fef4b construction uses the P2 M Global Theory BSP mk tr eq smul   tr b17c013fef4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrismaticFCrystalFrobeniusPullbackBasis.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrismaticFCrystalFrobeniusPullbackBasis.lean#L52-L63

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHomEisensteinSpanAndNonZeroDivisorStatement
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalFrobeniusPullbackBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP

theorem P2M_GlobalTheory_BSP_mk_tr_eq_smul___tr_b17c013fef4b {l : ℕ} {R : Type} [CommRing R] (M : FCrys l R) {P P' : Obj l R} (f : Hom P P')
    (d : ↥P.I) (d' : ↥P'.I) (x mx : M.M P) (k : ℕ) (hreg : IsSMulRegular (M.M P') (f.f d))
    (h : IsFrac (d : P.A) (M.Φ P d x) mx k) :
    LocalizedModule.mk (M.tr f mx) (1 : Submonoid.powers (d' : P'.A)) = f.f d ^ k • M.Φ P' d' (M.tr f x) := by sorry

alias «GlobalTheory».«BSP».«mk_tr_eq_smul_Φ_tr» := P2M_GlobalTheory_BSP_mk_tr_eq_smul___tr_b17c013fef4b
