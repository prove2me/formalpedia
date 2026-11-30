-- Prove2me | Theorems.hex_ed.hex_13.Thm_PositivityTheory_HtPt_Rb_moore
-- name    : PositivityTheory.HtPt.Rb.moore
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:39:55.300151+00:00
-- url     : https://prove2.me/theorems/ed1375ab-12c6-4241-90e8-50bfdda93661
-- title:
--   Rb: moore
-- statement:
--   The Rb construction uses the moore property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbFund.lean#L184-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbFund.lean#L184-L247

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
open GlobalTheory.CompanionTheory.Ar.GR.FundGen Polynomial

theorem PositivityTheory.HtPt.Rb.moore : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ σ : MulChar F R, (∀ a b, σ (a + b) - σ a - σ b ∈ Ideal.span {(p : R)}) → ∀ l : F → R, (∀ a b, l (a + b) - l a - l b ∈ Ideal.span {(p : R)}) → ∃ β : Fin f → R, (∀ a, l a - ∑ n, β n * (σ ^ p ^ (n : ℕ)) a ∈ Ideal.span {(p : R)}) ∧ ∀ β' : Fin f → R, (∀ a, l a - ∑ n, β' n * (σ ^ p ^ (n : ℕ)) a ∈ Ideal.span {(p : R)}) → ∀ n, β n - β' n ∈ Ideal.span {(p : R)} := by sorry
