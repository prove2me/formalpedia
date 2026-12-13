-- Prove2me | Theorems.hex_fb.hex_a6.Thm_GlobalTheory_LatJet_count_cons_eq_single_add
-- name    : GlobalTheory.LatJet.count_cons_eq_single_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:43:36.832016+00:00
-- url     : https://prove2.me/theorems/fba6881e-3a91-56ae-813d-832bfefe74ef
-- title:
--   Lat Jet: count cons eq single add
-- statement:
--   The Lat Jet construction uses the count cons eq single add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetRingProdEqFactorialSmul.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetRingProdEqFactorialSmul.lean#L8-L14

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_b6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingProdEqFactorialSmul
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatJet
open scoped Classical
open GlobalTheory GlobalTheory.LatJet

theorem GlobalTheory.LatJet.count_cons_eq_single_add {I : Type} [DecidableEq I] (a : I) (l : List I) (i : I) :
    (a :: l).count i = (Pi.single a 1 : I → ℕ) i + l.count i := by sorry
