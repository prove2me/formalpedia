-- Prove2me | Theorems.hex_ef.hex_3b.Thm_GlobalTheory_IdealPowerMembership_main
-- name    : GlobalTheory.IdealPowerMembership.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:08:52.119133+00:00
-- url     : https://prove2.me/theorems/ef3b5ec5-c589-549a-a230-55c75da23364
-- title:
--   Ideal Power Membership: main
-- statement:
--   The Ideal Power Membership construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Imports.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Imports.lean#L7-L38

import Mathlib
import Definitions.hex_a7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IdealPowerMembership
open MvPolynomial

theorem GlobalTheory.IdealPowerMembership.main : ∀ (K L : Type) [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : FiniteDimensional K L], ∃ (f : MvPolynomial (Fin (Module.finrank K L)) K), MvPolynomial.IsHomogeneous f (Module.finrank K L) ∧ ∀ (x : L), (Algebra.norm K : L → K) x = (MvPolynomial.eval fun (i : Fin (Module.finrank K L)) ↦ ((Module.Basis.repr (Module.finBasis K L) : L → Fin (Module.finrank K L) →₀ K) x : Fin (Module.finrank K L) → K) i : MvPolynomial (Fin (Module.finrank K L)) K → K) f := by sorry
