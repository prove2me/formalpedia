-- Prove2me | Theorems.hex_f8.hex_3b.Thm_GlobalTheory_CompanionTheory_NilChangeVar_eq_zero_of_mulVec
-- name    : GlobalTheory.CompanionTheory.NilChangeVar.eq_zero_of_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:17:34.616499+00:00
-- url     : https://prove2.me/theorems/f83b68a9-c98e-5fa7-85d4-10e2a1760ffb
-- title:
--   Nil Change Var: eq zero of mul Vec
-- statement:
--   The Nil Change Var construction uses the eq zero of mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfCommuteOfSeparable.lean#L206-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfCommuteOfSeparable.lean#L206-L209

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_f5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfCommuteOfSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilChangeVar
variable {n : ℕ}
local notation "cj" => (starRingEnd ℂ)
local notation "Mx" => Matrix (Fin n) (Fin n) ℂ

theorem GlobalTheory.CompanionTheory.NilChangeVar.eq_zero_of_mulVec {M : Mx} (h : ∀ y, M *ᵥ y = 0) : M = 0 := by sorry
