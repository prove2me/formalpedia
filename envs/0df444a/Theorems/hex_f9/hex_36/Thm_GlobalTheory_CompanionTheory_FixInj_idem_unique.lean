-- Prove2me | Theorems.hex_f9.hex_36.Thm_GlobalTheory_CompanionTheory_FixInj_idem_unique
-- name    : GlobalTheory.CompanionTheory.FixInj.idem_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:57:20.931642+00:00
-- url     : https://prove2.me/theorems/f9369899-27b1-4c84-9128-cb806221f212
-- title:
--   Fix Inj: idem unique
-- statement:
--   The Fix Inj construction uses the idem unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentSumInjective.lean#L91-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentSumInjective.lean#L91-L108

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2a.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentSumInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixInj
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.FixInj.idem_unique : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ) (e e' : ZMod (l ^ n) → A.A), (haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩; CompleteOrthogonalIdempotents e ∧ CompleteOrthogonalIdempotents e') → A.idemSum n e = A.idemSum n e' → e = e' := by sorry
