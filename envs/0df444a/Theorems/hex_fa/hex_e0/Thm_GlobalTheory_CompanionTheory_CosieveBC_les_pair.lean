-- Prove2me | Theorems.hex_fa.hex_e0.Thm_GlobalTheory_CompanionTheory_CosieveBC_les_pair
-- name    : GlobalTheory.CompanionTheory.CosieveBC.les_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:45:49.25147+00:00
-- url     : https://prove2.me/theorems/fae01108-bf32-4644-805b-70c38442aaa0
-- title:
--   Cosieve BC: les pair
-- statement:
--   The Cosieve BC construction uses the les pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubsingletonTensor.lean#L59-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubsingletonTensor.lean#L59-L92

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Definitions.hex_15.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BalancedLiftTmul
import Definitions.hex_14.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
universe w w'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveBC
open CrystallineSemistableComparison.CechClassBoundaries
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {ι : Type} {N : ι → Type}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

theorem GlobalTheory.CompanionTheory.CosieveBC.les_pair {A B D : ι → Cx.{w} R} {A' B' D' : Cx.{w'} R'}
    (f : ∀ i, Cx.Hom (A i) (B i) (RingHom.id R)) (g : ∀ i, Cx.Hom (B i) (D i) (RingHom.id R))
    (f' : Cx.Hom A' B' (RingHom.id R')) (g' : Cx.Hom B' D' (RingHom.id R'))
    (hf : ∀ i n, Function.Injective ((f i).f n)) (hfg : ∀ i n, Function.Exact ((f i).f n) ((g i).f n))
    (hg : ∀ i n, Function.Surjective ((g i).f n))
    (hf' : ∀ n, Function.Injective (f'.f n)) (hfg' : ∀ n, Function.Exact (f'.f n) (g'.f n))
    (hg' : ∀ n, Function.Surjective (g'.f n))
    (φA : ∀ i, N i → Cx.Hom (A i) A' σ) (φB : ∀ i, N i → Cx.Hom (B i) B' σ) (φD : ∀ i, N i → Cx.Hom (D i) D' σ)
    (c1 : ∀ i m k x, (φB i m).f k ((f i).f k x) = f'.f k ((φA i m).f k x))
    (c2 : ∀ i m k x, (φD i m).f k ((g i).f k x) = g'.f k ((φB i m).f k x)) :
    ∃ (δ : ∀ i k, (D i).H k →ₗ[R] (A i).H (k + 1)) (δ' : ∀ k, D'.H k →ₗ[R'] A'.H (k + 1)),
      (∀ i, Function.Injective ((f i).mapH 0)) ∧ (∀ i k, Function.Exact ((f i).mapH k) ((g i).mapH k)) ∧
      (∀ i k, Function.Exact ((g i).mapH k) (δ i k)) ∧ (∀ i k, Function.Exact (δ i k) ((f i).mapH (k + 1))) ∧
      Function.Injective (f'.mapH 0) ∧ (∀ k, Function.Exact (f'.mapH k) (g'.mapH k)) ∧
      (∀ k, Function.Exact (g'.mapH k) (δ' k)) ∧ (∀ k, Function.Exact (δ' k) (f'.mapH (k + 1))) ∧
      ∀ i m k z, δ' k ((φD i m).mapH k z) = (φA i m).mapH (k + 1) (δ i k z) := by sorry
