-- Prove2me | Theorems.hex_ec.hex_52.Thm_LateralTheory_CohomologicalPurity_TubeCut_imSv_add
-- name    : LateralTheory.CohomologicalPurity.TubeCut.imSv_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:55:04.316513+00:00
-- url     : https://prove2.me/theorems/ec523fda-2eb1-54a1-999c-3acbbf5cbcd2
-- title:
--   Tube Cut: im Sv add
-- statement:
--   The Tube Cut construction uses the im Sv add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugSurjPf.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugSurjPf.lean#L54-L57

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_6b.hex_d4.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugSurjPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
variable {R : Type} [CommRing R]

theorem LateralTheory.CohomologicalPurity.TubeCut.imSv_add {K L : PCx R} (φ : K ⟶ L) (n : ℕ) {T : Scheme.{0}} (y z : (L.X n).obj (op T)) :
    imSv φ n y ⊓ imSv φ n z ≤ imSv φ n (y + z) := by sorry
