-- Prove2me | Theorems.hex_dc.hex_00.Thm_GlobalTheory_CuspEntries_mem_unipRad_two_stdSum
-- name    : GlobalTheory.CuspEntries.mem_unipRad_two_stdSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:09:12.948021+00:00
-- url     : https://prove2.me/theorems/dc005302-6386-4476-b148-23f843fad1c9
-- title:
--   Cusp Entries: mem unip Rad two std Sum
-- statement:
--   The Cusp Entries construction uses the mem unip Rad two std Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubsingletonJacquetIff.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubsingletonJacquetIff.lean#L17-L23

import Mathlib
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_91.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubsingletonJacquetIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.CuspEntries

theorem GlobalTheory.CuspEntries.mem_unipRad_two_stdSum {R : Type} [CommRing R] {r t N : ℕ} (h : r + t = N) (u : GL (Fin N) R) :
    u ∈ unipRad R (two (stdSum h)) ↔ ∀ a b : Fin N, ¬ ((a : ℕ) < r ∧ r ≤ (b : ℕ)) →
      (u : Matrix (Fin N) (Fin N) R) a b = (1 : Matrix (Fin N) (Fin N) R) a b := by sorry
