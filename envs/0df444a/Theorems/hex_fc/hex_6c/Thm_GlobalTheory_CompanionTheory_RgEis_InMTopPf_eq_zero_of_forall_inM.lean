-- Prove2me | Theorems.hex_fc.hex_6c.Thm_GlobalTheory_CompanionTheory_RgEis_InMTopPf_eq_zero_of_forall_inM
-- name    : GlobalTheory.CompanionTheory.RgEis.InMTopPf.eq_zero_of_forall_inM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:01:42.062682+00:00
-- url     : https://prove2.me/theorems/fc6c14a5-b0cf-5f7e-9956-0b7bc0782a66
-- title:
--   In MTop Pf: eq zero of forall in M
-- statement:
--   The In MTop Pf construction uses the eq zero of forall in M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfForallInM.lean#L78-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfForallInM.lean#L78-L99

import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_35.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfForallInM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEis GlobalTheory.CompanionTheory.RgEis.InMTopPf
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.RgEis.InMTopPf.eq_zero_of_forall_inM (x : FiniteAdeleRing (𝓞 k) k) (hx : ∀ M : ℕ, M ≠ 0 → InM M x) : x = 0 := by sorry
