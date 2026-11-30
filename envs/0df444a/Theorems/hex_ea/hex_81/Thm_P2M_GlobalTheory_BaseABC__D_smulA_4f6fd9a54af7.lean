-- Prove2me | Theorems.hex_ea.hex_81.Thm_P2M_GlobalTheory_BaseABC__D_smulA_4f6fd9a54af7
-- name    : P2M_GlobalTheory_BaseABC__D_smulA_4f6fd9a54af7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:14.200723+00:00
-- url     : https://prove2.me/theorems/ea810fa6-0e8b-5c9d-98d7-2bbe0c954349
-- title:
--   P2 M Global Theory Base ABC  D smul A 4f6fd9a54af7: P2 M Global Theory Base ABC  D smul A 4f6fd9a54af7
-- statement:
--   The P2 M Global Theory Base ABC  D smul A 4f6fd9a54af7 construction uses the P2 M Global Theory Base ABC  D smul A 4f6fd9a54af7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiGammaReductionBaseLatticeBounds.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiGammaReductionBaseLatticeBounds.lean#L103-L107

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
import Definitions.hex_1d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantsReductionIsLatticeStatement
import Definitions.hex_60.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaReductionBaseLatticeBounds
import Theorems.hex_c5.hex_36.Thm_P2M_GlobalTheory_WachTie_MatF__D_smulA_85e4617f0208

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BaseABC
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    (W : LocWach PD LL O v n₀)

theorem P2M_GlobalTheory_BaseABC__D_smulA_4f6fd9a54af7 (T : LocLat G Qp LL O) (a : LetA O n₀) (x : W.DD T) :
    W.φD T (a • x) = W.φA a • W.φD T x := by sorry

alias «GlobalTheory».«BaseABC».«φD_smulA» := P2M_GlobalTheory_BaseABC__D_smulA_4f6fd9a54af7
