-- Prove2me | Theorems.hex_ec.hex_9a.Thm_GlobalTheory_NL_FullDown_pow_mem
-- name    : GlobalTheory.NL.FullDown.pow_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:55:16.307133+00:00
-- url     : https://prove2.me/theorems/ec9a167c-a18e-58ea-ba3d-859d99fe4d8b
-- title:
--   Full Down: pow mem
-- statement:
--   The Full Down construction uses the pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeFullDescends.lean#L303-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeFullDescends.lean#L303-L353

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeFullDescends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FullDown
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem GlobalTheory.NL.FullDown.pow_mem (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) {M : Type} [AddCommGroup M]
    [Module LL M] (e : ↥(W.N T) →+ (ℤ → M)) (lv : LetA O n → PowerSeries LL)
    (he : ∀ (a : LetA O n) x, e (a • x) = conv (lv a) (e x))
    (Λ : Submodule LL (ℤ → M)) (hΛ : ∀ (a : PowerSeries LL), ∀ f ∈ Λ, conv a f ∈ Λ)
    (hφ : ∀ (x : ↥(W.N T)) (m : ℕ) (hx : W.Q ^ m • W.φD T (x : W.DD T) ∈ W.N T), e ⟨_, hx⟩ ∈ Λ) :
    ∃ k : ℕ, ∀ y : ↥(W.N T), e (W.Q ^ k • y) ∈ Λ := by sorry
