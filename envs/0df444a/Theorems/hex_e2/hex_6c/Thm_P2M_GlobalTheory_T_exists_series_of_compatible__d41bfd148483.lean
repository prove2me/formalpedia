-- Prove2me | Theorems.hex_e2.hex_6c.Thm_P2M_GlobalTheory_T_exists_series_of_compatible__d41bfd148483
-- name    : P2M_GlobalTheory_T_exists_series_of_compatible__d41bfd148483
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:50:52.441508+00:00
-- url     : https://prove2.me/theorems/e26cce0c-7d33-58fb-8fe5-6305fbdb347b
-- title:
--   P2 M Global Theory T exists series of compatible  d41bfd148483: P2 M Global Theory T exists series of compatible  d41bfd148483
-- statement:
--   The P2 M Global Theory T exists series of compatible  d41bfd148483 construction uses the P2 M Global Theory T exists series of compatible  d41bfd148483 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeriesOfCompatibleStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeriesOfCompatibleStatement.lean#L9-L10

import Mathlib
import Definitions.hex_4f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeriesOfCompatible
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
import Definitions.hex_25.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeriesOfCompatibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_series_of_compatible__d41bfd148483 : ∀ (p : ℕ) (O σ : Type) [CommRing O] [Fintype σ] [IsAdicComplete (Ideal.span {(p : O)}) O] (A : ℕ → Type) [∀ n, CommRing (A n)] [∀ n, Algebra O (A n)], (∀ n, IsHausdorff (Ideal.span {(p : A n)}) (A n)) → ∀ (x : ∀ n, σ → A n) (E : ∀ n, MvPowerSeries σ O →ₐ[O] A n) (t : ∀ n, A n), (∀ n, IsEval p (x n) (E n)) → (∀ n, ∃ f, E n f = t n) → (∀ n f, E (n + 1) f = t (n + 1) → E n f = t n) → (∀ m N : ℕ, ∃ n, ∀ f, E n f = 0 → ∀ α : σ →₀ ℕ, α.degree < N → (p : O) ^ m ∣ coeff α f) → ∃ g, ∀ n, E n g = t n := by sorry

alias «GlobalTheory».«T».«exists_series_of_compatible'» := P2M_GlobalTheory_T_exists_series_of_compatible__d41bfd148483
