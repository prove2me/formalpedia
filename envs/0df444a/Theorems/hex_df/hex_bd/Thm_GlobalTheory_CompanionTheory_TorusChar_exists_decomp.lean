-- Prove2me | Theorems.hex_df.hex_bd.Thm_GlobalTheory_CompanionTheory_TorusChar_exists_decomp
-- name    : GlobalTheory.CompanionTheory.TorusChar.exists_decomp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:27:06.343125+00:00
-- url     : https://prove2.me/theorems/dfbd1817-f754-5a4c-b8b4-f5ce85b37ab6
-- title:
--   Torus Char: exists decomp
-- statement:
--   The Torus Char construction uses the exists decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L257-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L257-L272

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryCharacterFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusChar
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {σ : L →+* L} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.TorusChar.exists_decomp {ϖ : L} (h0 : ϖ ≠ 0) (hσ : σ ϖ = ϖ)
    (hϖ : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    (hσv : ∀ x, Valued.v (σ x) = Valued.v x) {t : GU σ n} (ht : IsDiagM (t : GL (Fin n) L)) :
    ∃ k ∈ KU σ n, IsDiagM (k : GL (Fin n) L) ∧ t = tU h0 hσ n (ordVec t) * k := by sorry
