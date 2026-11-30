-- Prove2me | Theorems.hex_e7.hex_6c.Thm_GlobalTheory_T_exists_admissiblePlacesContainingPrime_superset_mono
-- name    : GlobalTheory.T.exists_admissiblePlacesContainingPrime_superset_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:03:57.0438+00:00
-- url     : https://prove2.me/theorems/e76c76af-e467-5f5d-a6fa-7d73746ec054
-- title:
--   T: exists admissible Places Containing Prime superset mono
-- statement:
--   The T construction uses the exists admissible Places Containing Prime superset mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsAdmissiblePlacesContainingPrimeSupersetMonStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsAdmissiblePlacesContainingPrimeSupersetMonStatement.lean#L7-L8

import Mathlib
import Definitions.hex_12.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdmissiblePlacesContainingPrimeSupersetMon
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_22.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdmissiblePlacesContainingPrimeSupersetMonStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_admissiblePlacesContainingPrime_superset_mono : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F], 0 < p → (∀ S₀ : Finset (HeightOneSpectrum (𝓞 F)), ∃ S, S₀ ⊆ S ∧ AdmP p F S) ∧ ∀ S T : Finset (HeightOneSpectrum (𝓞 F)), S ⊆ T → AdmP p F S → AdmP p F T := by sorry
