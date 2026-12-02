-- Prove2me | Theorems.hex_e4.hex_84.Thm_LateralTheory_EtaleFoundations_TwTorsPf_ex_eq
-- name    : LateralTheory.EtaleFoundations.TwTorsPf.ex_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:41:12.595509+00:00
-- url     : https://prove2.me/theorems/e48443fd-a2af-51d5-8e95-cd21eaa73671
-- title:
--   Tw Tors Pf: ex eq
-- statement:
--   The Tw Tors Pf construction uses the ex eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwTorsPfR.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwTorsPfR.lean#L41-L42

import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
import Definitions.hex_c2.hex_0c.Def_Development_EtaleCohomology_TateTwists_TwTorsPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwTorsPf
variable {q : ℕ} [NeZero q] {k : Type} [Field k]

theorem LateralTheory.EtaleFoundations.TwTorsPf.ex_eq (ζ0 ξ : Prim q k) {m : ℕ} (h : ζ0.1 ^ m = ξ.1) : (ex ζ0 ξ : ZMod q) = m := by sorry
