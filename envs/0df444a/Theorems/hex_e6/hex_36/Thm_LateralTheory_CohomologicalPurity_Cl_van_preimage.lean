-- Prove2me | Theorems.hex_e6.hex_36.Thm_LateralTheory_CohomologicalPurity_Cl_van_preimage
-- name    : LateralTheory.CohomologicalPurity.Cl.van_preimage
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:53.696179+00:00
-- url     : https://prove2.me/theorems/e6366b22-0f80-5001-b462-30ea5e28f839
-- title:
--   Cl: van preimage
-- statement:
--   The Cl construction uses the van preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafVanPf.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafVanPf.lean#L8-L21

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_17.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafVanPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.Cl.van_preimage {d : ℕ} (P : SP d) (V : P.X.affineOpens) :
    off Γ(P.X, V.1) (P.ι.ker.ideal V) = V.2.fromSpec ⁻¹ᵁ P.U := by sorry
