-- Prove2me | Theorems.hex_e5.hex_21.Thm_GlobalTheory_CompanionTheory_RepFinSubq_exists_series
-- name    : GlobalTheory.CompanionTheory.RepFinSubq.exists_series
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:10:51.174253+00:00
-- url     : https://prove2.me/theorems/e521d3ae-138b-5880-bc16-100ed4e1c2a3
-- title:
--   Rep Fin Subq: exists series
-- statement:
--   The Rep Fin Subq construction uses the exists series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSubquotients.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSubquotients.lean#L12-L23

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SubOfEig
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_91.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSubquotients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SmGL GlobalTheory.PRep PositivityTheory.Rg.BcN.F2 GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RepFinSubq
variable {F G V W : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

theorem GlobalTheory.CompanionTheory.RepFinSubq.exists_series {ρ : Representation F G V} (h : HasFiniteLength ρ) :
    ∃ (N : ℕ) (S : Fin (N + 1) → Subrepresentation ρ), Monotone S ∧ S 0 = ⊥ ∧ S (Fin.last N) = ⊤ ∧
      ∀ t : Fin N, S t.castSucc ⋖ S t.succ := by sorry
