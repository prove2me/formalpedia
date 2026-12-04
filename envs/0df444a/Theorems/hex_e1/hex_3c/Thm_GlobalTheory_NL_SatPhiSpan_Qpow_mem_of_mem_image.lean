-- Prove2me | Theorems.hex_e1.hex_3c.Thm_GlobalTheory_NL_SatPhiSpan_Qpow_mem_of_mem_image
-- name    : GlobalTheory.NL.SatPhiSpan.Qpow_mem_of_mem_image
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:21:02.382482+00:00
-- url     : https://prove2.me/theorems/e13c301f-3942-5ccb-9bd9-ba9665ab13f2
-- title:
--   Sat Phi Span: Qpow mem of mem image
-- statement:
--   The Sat Phi Span construction uses the Qpow mem of mem image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachSaturationQPowerMemFrobeniusSpan.lean#L190-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachSaturationQPowerMemFrobeniusSpan.lean#L190-L204

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
import Definitions.hex_aa.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationQPowerMemFrobeniusSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.SatPhiSpan
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.Coker
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W}

theorem GlobalTheory.NL.SatPhiSpan.Qpow_mem_of_mem_image {T₁ T₂ : LocLat G Qp LL O} (π : LatHom T₁.L T₂.L)
    {S : Submodule (LetA O n) (W.DD T₂)} (hS : (W.N T₁).map (mapA W π) ≤ S)
    {w : W.DD T₂} (hw : w ∈ (W.N T₁).map (mapA W π)) : ∃ j : ℕ, W.Q ^ j • w ∈ φspan W T₂ S := by sorry
