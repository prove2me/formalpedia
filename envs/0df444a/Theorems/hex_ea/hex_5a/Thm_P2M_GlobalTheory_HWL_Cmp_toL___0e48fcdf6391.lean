-- Prove2me | Theorems.hex_ea.hex_5a.Thm_P2M_GlobalTheory_HWL_Cmp_toL___0e48fcdf6391
-- name    : P2M_GlobalTheory_HWL_Cmp_toL___0e48fcdf6391
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:13:02.395812+00:00
-- url     : https://prove2.me/theorems/ea5ab6fe-9300-5042-a2cd-f6057580c6a7
-- title:
--   P2 M Global Theory HWL Cmp to L   0e48fcdf6391: P2 M Global Theory HWL Cmp to L   0e48fcdf6391
-- statement:
--   The P2 M Global Theory HWL Cmp to L   0e48fcdf6391 construction uses the P2 M Global Theory HWL Cmp to L   0e48fcdf6391 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodDiscExtensionTateElement.lean#L247-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodDiscExtensionTateElement.lean#L247-L258

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s}
open TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : _root_.Formalism.WeaklyAdmissibleFiltrations.PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : _root_.GlobalTheory.HWL.WGam PD LL O v n s}

theorem P2M_GlobalTheory_HWL_Cmp_toL___0e48fcdf6391 (R : _root_.GlobalTheory.HWL.WSer Γ) (a : _root_.Formalism.BasicNotions.LetA O n) :
    _root_.GlobalTheory.HWL.Cmp.toL O LL n (_root_.Formalism.BasicNotions.letφ R.φ₀ a) = _root_.GlobalTheory.HWL.Cmp.φL LL n PD.p (_root_.GlobalTheory.HWL.Cmp.toL O LL n a) := by sorry

alias «GlobalTheory».«HWL».«Cmp».«toL_φ» := P2M_GlobalTheory_HWL_Cmp_toL___0e48fcdf6391
