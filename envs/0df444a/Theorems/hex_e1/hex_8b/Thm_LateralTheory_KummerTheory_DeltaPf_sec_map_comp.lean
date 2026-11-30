-- Prove2me | Theorems.hex_e1.hex_8b.Thm_LateralTheory_KummerTheory_DeltaPf_sec_map_comp
-- name    : LateralTheory.KummerTheory.DeltaPf.sec_map_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:27:02.661172+00:00
-- url     : https://prove2.me/theorems/e18bd283-c01d-5d7e-ad28-ea56c4ce33e2
-- title:
--   Delta Pf: sec map comp
-- statement:
--   The Delta Pf construction uses the sec map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DeltaPf.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DeltaPf.lean#L15-L16

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_91.hex_18.Def_Development_EtaleCohomology_KummerTheory_DeltaPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DeltaPf
open LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
variable {R : Type} [CommRing R]

theorem LateralTheory.KummerTheory.DeltaPf.sec_map_comp {F G K : Shv R} (φ : F ⟶ G) (ψ : G ⟶ K) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (φ ≫ ψ) x = Sec.map ψ (Sec.map φ x) := by sorry
