-- Prove2me | Theorems.hex_fb.hex_cb.Thm_GlobalTheory_CompanionTheory_GE_KerSeq_epi_sumMap_of_opSeq
-- name    : GlobalTheory.CompanionTheory.GE.KerSeq.epi_sumMap_of_opSeq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:57:07.455555+00:00
-- url     : https://prove2.me/theorems/fbcb106f-f569-59d8-88f1-934fe73095d7
-- title:
--   Ker Seq: epi sum Map of op Seq
-- statement:
--   The Ker Seq construction uses the epi sum Map of op Seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OperatorSequenceSumEpi.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OperatorSequenceSumEpi.lean#L11-L30

import Mathlib
import Definitions.hex_4d.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerSCShortExact
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_03.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OperatorSequenceSumEpi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.KerSeq

theorem GlobalTheory.CompanionTheory.GE.KerSeq.epi_sumMap_of_opSeq {X : Scheme.{0}} {k : ℕ} {M : ℕ → X.Modules}
    {T : Fin k → ∀ e, M e ⟶ M (e + 1)} {d : ℕ} (h : OpSeq k M T d) (e : ℕ) :
    Epi (KerSeq.sumMap T d e) := by sorry
