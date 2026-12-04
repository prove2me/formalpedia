-- Prove2me | Theorems.hex_f0.hex_3b.Thm_P2M_GlobalTheory_NL_NygaardFrobeniusPower_Q_pow___mem_422b79dcb3f8
-- name    : P2M_GlobalTheory_NL_NygaardFrobeniusPower_Q_pow___mem_422b79dcb3f8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:04:23.772483+00:00
-- url     : https://prove2.me/theorems/f03b6fb3-2a1d-530e-9c30-43950dba3ebe
-- title:
--   P2 M Global Theory NL Nygaard Frobenius Power Q pow   mem 422b79dcb3f8: P2 M Global Theory NL Nygaard Frobenius Power Q pow   mem 422b79dcb3f8
-- statement:
--   The P2 M Global Theory NL Nygaard Frobenius Power Q pow   mem 422b79dcb3f8 construction uses the P2 M Global Theory NL Nygaard Frobenius Power Q pow   mem 422b79dcb3f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineExtensionIntegralCocycleAllPlaces.lean#L61-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineExtensionIntegralCocycleAllPlaces.lean#L61-L74

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_cb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeGaloisTrivialModUniformizer
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumpsStatement
import Definitions.hex_18.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNOfMapMemSaturatedStatement
import Definitions.hex_cd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAndDecompletion
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
import Definitions.hex_7c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevLawsOfEvLaw
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionIntegralCocycleAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.NygaardFrobeniusPower
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_GlobalTheory_NL_NygaardFrobeniusPower_Q_pow___mem_422b79dcb3f8 [NeZero n] (T : LocLat G Qp LL O) (M : ZMod n → ℕ)
    (hM : ∀ i, ∀ x ∈ W.Nl T (i - 1), W.Q ^ (M i) • W.φD T x ∈ W.N T)
    (x : W.DD T) (hx : x ∈ W.N T) : W.Q ^ (mx M) • W.φD T x ∈ W.N T := by sorry

alias «GlobalTheory».«NL».«NygaardFrobeniusPower».«Q_pow_φ_mem» := P2M_GlobalTheory_NL_NygaardFrobeniusPower_Q_pow___mem_422b79dcb3f8
