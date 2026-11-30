-- Prove2me | Theorems.hex_fc.hex_ab.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_tr_arithN
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.tr_arithN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:37:34.928651+00:00
-- url     : https://prove2.me/theorems/fcaba26b-f16d-5fbd-82de-8a968a14e2f8
-- title:
--   Good Places Alt: tr arith N
-- statement:
--   The Good Places Alt construction uses the tr arith N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L318-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L318-L339

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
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
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.tr_arithN (l D y M r a sg : ℕ) (hl : 3 ≤ l) (hD : 1 ≤ D)
    (hs : (y * D + M) * l ≤ sg * (D * (l - 1) ^ 2)) (ha : (l - 1) * a ≤ l * r) (hsa : sg < a) :
    ∃ e : ℕ, (l - 1) * r = y + ((a - sg) + e) ∧ M ≤ D * e := by sorry
