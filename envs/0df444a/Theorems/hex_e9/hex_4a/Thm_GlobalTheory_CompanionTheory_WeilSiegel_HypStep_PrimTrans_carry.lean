-- Prove2me | Theorems.hex_e9.hex_4a.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_PrimTrans_carry
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimTrans.carry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:05:44.999294+00:00
-- url     : https://prove2.me/theorems/e94a2aef-a790-5ed6-a4f9-af3554ac89ae
-- title:
--   Prim Trans: carry
-- statement:
--   The Prim Trans construction uses the carry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveVectorExtendsHyperbolic.lean#L14-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveVectorExtendsHyperbolic.lean#L14-L41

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

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimTrans.carry {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {σ : A →+* A}
    {J : Matrix n n A} (hσ : ∀ a, σ (σ a) = a) (hJ : ∀ i j, σ (J j i) = J i j) (y y' : n → A)
    (hy : hform σ J y y = 0) (hy' : hform σ J y' y' = 0) (hu : IsUnit (hform σ J y' y)) :
    ∃ g ∈ UJ σ J, (g : Matrix n n A) *ᵥ y = y' := by sorry
