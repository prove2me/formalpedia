-- Prove2me | Theorems.hex_fb.hex_ed.Thm_GlobalTheory_T_conjugation_invariant_valuation_field
-- name    : GlobalTheory.T.conjugation_invariant_valuation_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:04:09.523026+00:00
-- url     : https://prove2.me/theorems/fbedb605-ac5d-553e-ab27-fe298cc29a95
-- title:
--   T: conjugation invariant valuation field
-- statement:
--   The T construction uses the conjugation invariant valuation field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjugationInvariantValuationFieldStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjugationInvariantValuationFieldStatement.lean#L9-L10

import Mathlib
import Definitions.hex_cd.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugationInvariantValuationField
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugationInvariantValuationFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conjugation_invariant_valuation_field : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}, IsCMExt F E σ → ∀ (v : HeightOneSpectrum (𝓞 F)), IsField (Fv F v ⊗[F] E) → ∃ W : Valuation (Fv F v ⊗[F] E) ℝ≥0, (∀ a, W a = absFin F v a) ∧ ∀ a, W (sigR (Fv F v) σ a) = W a := by sorry
