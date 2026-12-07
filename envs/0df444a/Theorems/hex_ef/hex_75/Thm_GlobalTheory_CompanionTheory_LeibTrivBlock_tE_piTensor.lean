-- Prove2me | Theorems.hex_ef.hex_75.Thm_GlobalTheory_CompanionTheory_LeibTrivBlock_tE_piTensor
-- name    : GlobalTheory.CompanionTheory.LeibTrivBlock.tE_piTensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:29.765803+00:00
-- url     : https://prove2.me/theorems/ef75cfb3-11df-51cf-be13-0526f1c97678
-- title:
--   Leib Triv Block: t E pi Tensor
-- statement:
--   The Leib Triv Block construction uses the t E pi Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictionProductRankZeroRight.lean#L120-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictionProductRankZeroRight.lean#L120-L137

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiProductSingleFactorEquiv
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_cc.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionProductRankZeroRight
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibTrivBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LeibTrivBlock.tE_piTensor {i : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π₁ : Representation ℂ (GL (Fin (i + 1)) k) V) (π₂ : Representation ℂ (GL (Fin 0) k) W)
    (p : parab k (two (stdSum (rfl : (i + 1) + 0 = (i + 1) + 0)))) (y : ⨂[ℂ] x, TwoT V W x) :
    BZRes.tE V W (piTensor (twoRep π₁ π₂) (leviProj k (two (stdSum (rfl : (i + 1) + 0 = (i + 1) + 0))) p) y) =
      actFst π₁ π₂ (p : GL (Fin (i + 1 + 0)) k) (BZRes.tE V W y) := by sorry
