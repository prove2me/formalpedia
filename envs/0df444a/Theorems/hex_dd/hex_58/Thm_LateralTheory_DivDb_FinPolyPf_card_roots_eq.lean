-- Prove2me | Theorems.hex_dd.hex_58.Thm_LateralTheory_DivDb_FinPolyPf_card_roots_eq
-- name    : LateralTheory.DivDb.FinPolyPf.card_roots_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:49:29.730063+00:00
-- url     : https://prove2.me/theorems/dd58de81-420e-4009-b933-152db87691a3
-- title:
--   Fin Poly Pf: card roots eq
-- statement:
--   The Fin Poly Pf construction uses the card roots eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinPolyPf.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinPolyPf.lean#L22-L23

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_7e.hex_74.Def_Development_EtaleCohomology_DivisorCycles_FinPolyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.FinPolyPf
variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}

theorem LateralTheory.DivDb.FinPolyPf.card_roots_eq (P : K[X]) : Multiset.card P.roots = P.natDegree := by sorry
