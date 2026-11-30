-- Prove2me | Theorems.hex_e7.hex_39.Thm_LateralTheory_DivDb_FinPolyPf_eq_of_roots
-- name    : LateralTheory.DivDb.FinPolyPf.eq_of_roots
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:34.136372+00:00
-- url     : https://prove2.me/theorems/e739e278-a72e-557f-a90b-99f14f675d0e
-- title:
--   Fin Poly Pf: eq of roots
-- statement:
--   The Fin Poly Pf construction uses the eq of roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinPolyPf.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinPolyPf.lean#L28-L31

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

theorem LateralTheory.DivDb.FinPolyPf.eq_of_roots (x : Matrix (Fin n) (Fin n) K) (P : K[X]) (hm : P.Monic)
    (h : x.charpoly.roots = P.roots) : x.charpoly = P := by sorry
