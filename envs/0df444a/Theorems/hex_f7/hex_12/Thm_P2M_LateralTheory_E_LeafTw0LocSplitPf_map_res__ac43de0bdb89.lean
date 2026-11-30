-- Prove2me | Theorems.hex_f7.hex_12.Thm_P2M_LateralTheory_E_LeafTw0LocSplitPf_map_res__ac43de0bdb89
-- name    : P2M_LateralTheory_E_LeafTw0LocSplitPf_map_res__ac43de0bdb89
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:57:52.870147+00:00
-- url     : https://prove2.me/theorems/f71297be-8480-59c2-80f2-c7aaf9969821
-- title:
--   P2 M Lateral Theory E Leaf Tw0 Loc Split Pf map res  ac43de0bdb89: P2 M Lateral Theory E Leaf Tw0 Loc Split Pf map res  ac43de0bdb89
-- statement:
--   The P2 M Lateral Theory E Leaf Tw0 Loc Split Pf map res  ac43de0bdb89 construction uses the P2 M Lateral Theory E Leaf Tw0 Loc Split Pf map res  ac43de0bdb89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocSplitOf.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocSplitOf.lean#L65-L67

import Definitions.hex_20.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensMonoPf
import Definitions.hex_49.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_ZModInj
import Definitions.hex_d8.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocSplitOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocSplitPf
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_E_LeafTw0LocSplitPf_map_res__ac43de0bdb89 {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U) :
    Sec.map φ (Sec.res g x) = Sec.res g (Sec.map φ x) := by sorry

alias «LateralTheory».«E».«LeafTw0LocSplitPf».«map_res'» := P2M_LateralTheory_E_LeafTw0LocSplitPf_map_res__ac43de0bdb89
