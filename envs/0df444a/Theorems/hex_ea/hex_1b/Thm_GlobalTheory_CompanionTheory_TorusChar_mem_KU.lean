-- Prove2me | Theorems.hex_ea.hex_1b.Thm_GlobalTheory_CompanionTheory_TorusChar_mem_KU
-- name    : GlobalTheory.CompanionTheory.TorusChar.mem_KU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:26:18.360622+00:00
-- url     : https://prove2.me/theorems/ea1b06fe-07da-54a3-bccc-b86d7573e864
-- title:
--   Torus Char: mem KU
-- statement:
--   The Torus Char construction uses the mem KU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L174-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L174-L194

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

theorem GlobalTheory.CompanionTheory.TorusChar.mem_KU {k : GU σ n} (hk : IsDiagM (k : GL (Fin n) L))
    (hv : ∀ i, Valued.v (((k : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i) = 1) : k ∈ KU σ n := by sorry
