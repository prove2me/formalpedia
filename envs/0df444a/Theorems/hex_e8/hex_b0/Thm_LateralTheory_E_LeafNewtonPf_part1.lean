-- Prove2me | Theorems.hex_e8.hex_b0.Thm_LateralTheory_E_LeafNewtonPf_part1
-- name    : LateralTheory.E.LeafNewtonPf.part1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:45.654476+00:00
-- url     : https://prove2.me/theorems/e8b05335-4017-5788-b4fe-9755d39320f1
-- title:
--   Leaf Newton Pf: part1
-- statement:
--   The Leaf Newton Pf construction uses the part1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNewtonPf.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNewtonPf.lean#L28-L37

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_9d.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafNewtonPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open LateralTheory LateralTheory.E LateralTheory.E.LeafNewtonPf

theorem LateralTheory.E.LeafNewtonPf.part1 {A B : Type 1} [CommRing A] [CommRing B] (φ : A →+* B) (c : ℕ → A) (h0 : c 0 = 1) (k : ℕ) :
    φ (LateralTheory.E.D2.newton c k) = LateralTheory.E.D2.newton (fun j => φ (c j)) k := by sorry
