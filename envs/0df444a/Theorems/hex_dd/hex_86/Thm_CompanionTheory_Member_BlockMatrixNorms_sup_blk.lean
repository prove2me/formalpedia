-- Prove2me | Theorems.hex_dd.hex_86.Thm_CompanionTheory_Member_BlockMatrixNorms_sup_blk
-- name    : CompanionTheory.Member.BlockMatrixNorms.sup_blk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:01:44.567674+00:00
-- url     : https://prove2.me/theorems/dd8671bc-f8f7-575a-970e-b333b1db4e5e
-- title:
--   Block Matrix Norms: sup blk
-- statement:
--   The Block Matrix Norms construction uses the sup blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAdelicHeightOrthogonalSumEmbeddingLeMul.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAdelicHeightOrthogonalSumEmbeddingLeMul.lean#L67-L81

import Mathlib
import Definitions.hex_35.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRightTranslate
import Definitions.hex_f5.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalSumEmbeddingLeMul
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.SquareComm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open CompanionTheory CompanionTheory.Member CompanionTheory.Member.BlockMatrixNorms

theorem CompanionTheory.Member.BlockMatrixNorms.sup_blk {A m n ι κ : Type} [CommRing A] [Fintype m] [Fintype n] [Fintype ι] [Fintype κ]
    (e : m ⊕ n ≃ ι) (φ : A → κ → NNReal) (hφ : ∀ k, φ 0 k = 0) (x : Matrix m m A) (y : Matrix n n A) :
    (Finset.univ.sup fun p : ι × ι × κ => φ (GlobalTheory.Doubling.blkMat e x y p.1 p.2.1) p.2.2) ≤
      max (Finset.univ.sup fun p : m × m × κ => φ (x p.1 p.2.1) p.2.2)
        (Finset.univ.sup fun p : n × n × κ => φ (y p.1 p.2.1) p.2.2) := by sorry
