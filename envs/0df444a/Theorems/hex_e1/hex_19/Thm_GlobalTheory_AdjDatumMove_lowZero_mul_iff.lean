-- Prove2me | Theorems.hex_e1.hex_19.Thm_GlobalTheory_AdjDatumMove_lowZero_mul_iff
-- name    : GlobalTheory.AdjDatumMove.lowZero_mul_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:01:46.500153+00:00
-- url     : https://prove2.me/theorems/e119e8bf-c0f8-58f4-8985-5fc32877f151
-- title:
--   Adj Datum Move: low Zero mul iff
-- statement:
--   The Adj Datum Move construction uses the low Zero mul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L34-L43

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdjDatumMove
variable {κ : Type} [CommRing κ] {n r : ℕ}

theorem GlobalTheory.AdjDatumMove.lowZero_mul_iff {G : GL (Fin n) κ} (hG : G ∈ blockTri (blk2 r)) (K : GL (Fin r) κ)
    (u : Matrix (Fin n) (Fin r) κ) : LowZero r (G.val * u * K.val) ↔ LowZero r u := by sorry
