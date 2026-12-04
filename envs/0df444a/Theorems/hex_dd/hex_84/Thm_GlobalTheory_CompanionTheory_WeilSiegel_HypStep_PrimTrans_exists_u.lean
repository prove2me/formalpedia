-- Prove2me | Theorems.hex_dd.hex_84.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_PrimTrans_exists_u
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimTrans.exists_u
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:05:33.903657+00:00
-- url     : https://prove2.me/theorems/dd8413d0-f244-5129-b100-d5970ac037fb
-- title:
--   Prim Trans: exists u
-- statement:
--   The Prim Trans construction uses the exists u property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveVectorExtendsHyperbolic.lean#L98-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveVectorExtendsHyperbolic.lean#L98-L144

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

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimTrans.exists_u {A : Type} [CommRing A] (σ : A →+* A) (hσ : ∀ a, σ (σ a) = a) (P₁ P₂ : Ideal A)
    (hmax : ∀ P : Ideal A, P.IsMaximal → P = P₁ ∨ P = P₂) {M : ℕ}
    (J : Matrix (Fin M) (Fin M) A) (w : Fin M → A) (b a : A)
    (hloc : ∀ P : Ideal A, P.IsMaximal → ∃ u : Fin M → A, b ∉ P ∨ a + hform σ J u w ∉ P) :
    ∃ u : Fin M → A, ∀ P : Ideal A, P.IsMaximal → b ∉ P ∨ a + hform σ J u w ∉ P := by sorry
