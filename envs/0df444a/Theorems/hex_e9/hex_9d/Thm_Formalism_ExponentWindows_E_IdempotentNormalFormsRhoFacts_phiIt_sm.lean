-- Prove2me | Theorems.hex_e9.hex_9d.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_sm
-- name    : Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.phiIt_sm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:31:43.525547+00:00
-- url     : https://prove2.me/theorems/e99d63f1-f537-462b-916f-171af000e0e7
-- title:
--   Idempotent Normal Forms Rho Facts: phi It sm
-- statement:
--   The Idempotent Normal Forms Rho Facts construction uses the phi It sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L125-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L125-L129

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.phiIt_sm {i : ZMod n} (k : ℕ) {a : PowerSeries O} {v : V} (hv : v ∈ sm a (L.N i)) :
    L.phiIt i k v ∈ sm ((⇑B.φ)^[k] a) (L.pull i k) := by sorry
