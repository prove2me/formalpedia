-- Prove2me | Theorems.hex_ff.hex_8b.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_PrimTrans_orbit_ring
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimTrans.orbit_ring
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:05:37.539486+00:00
-- url     : https://prove2.me/theorems/ff8b315a-a4b4-517e-a329-ee9ab9619833
-- title:
--   Prim Trans: orbit ring
-- statement:
--   The Prim Trans construction uses the orbit ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveVectorExtendsHyperbolic.lean#L187-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveVectorExtendsHyperbolic.lean#L187-L283

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_b5.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GermConstantsEqAlongAffineSpaceSquare
import Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveVectorExtendsHyperbolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimTrans
open GlobalTheory.CompanionTheory.SW.QuasiRefl Matrix

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimTrans.orbit_ring {A : Type} [CommRing A] (σ : A →+* A) (hσ : ∀ a, σ (σ a) = a)
    (h2 : IsUnit (2 : A)) (δ : A) (hδ : IsUnit δ) (hδs : σ δ = -δ) (P₁ P₂ : Ideal A)
    (hmax : ∀ P : Ideal A, P.IsMaximal → P = P₁ ∨ P = P₂) {M : ℕ}
    (J Ji : Matrix (Fin M) (Fin M) A) (hJi : J * Ji = 1) (hJ : ∀ i j, σ (J j i) = J i j)
    (x : Fin (M + 2) → A) (hprim : ∀ P : Ideal A, P.IsMaximal → ∃ i, x i ∉ P)
    (hiso : hform σ (hypOne J) x x = 0) :
    ∃ g ∈ UJ σ (hypOne J), (g : Matrix (Fin (M + 2)) (Fin (M + 2)) A) *ᵥ
      (Fin.cons 1 fun _ => 0 : Fin (M + 2) → A) = x := by sorry
