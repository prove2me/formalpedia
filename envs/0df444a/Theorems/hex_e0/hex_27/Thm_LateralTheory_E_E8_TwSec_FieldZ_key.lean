-- Prove2me | Theorems.hex_e0.hex_27.Thm_LateralTheory_E_E8_TwSec_FieldZ_key
-- name    : LateralTheory.E.E8.TwSec.FieldZ.key
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:54:12.395636+00:00
-- url     : https://prove2.me/theorems/e02748eb-0664-5b7e-990f-e49cb27b24e0
-- title:
--   Field Z: key
-- statement:
--   The Field Z construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwFieldZPf.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwFieldZPf.lean#L56-L63

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Definitions.hex_5a.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwFieldZPf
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
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.TwSec LateralTheory.E.E8.TwSec.FieldZ
variable {q : ℕ} [NeZero q] {K : Type} [CommRing K] [IsDomain K]

theorem LateralTheory.E.E8.TwSec.FieldZ.key (j : ℤ) (ζ : Prim q K) (c : ZMod q)
    (h : (ULift.up.{1} c • Submodule.Quotient.mk (Finsupp.single ζ (1 : ULift.{1} (ZMod q))) :
      (Prim q K →₀ ULift.{1} (ZMod q)) ⧸ twRel q j K) = 0) : c = 0 := by sorry
