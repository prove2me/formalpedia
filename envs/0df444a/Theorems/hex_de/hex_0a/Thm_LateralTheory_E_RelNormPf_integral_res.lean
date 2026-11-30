-- Prove2me | Theorems.hex_de.hex_0a.Thm_LateralTheory_E_RelNormPf_integral_res
-- name    : LateralTheory.E.RelNormPf.integral_res
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:23.086855+00:00
-- url     : https://prove2.me/theorems/de0ab8bc-93e6-5ae5-9277-2bd7159b9bee
-- title:
--   Rel Norm Pf: integral res
-- statement:
--   The Rel Norm Pf construction uses the integral res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPfGlue.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPfGlue.lean#L16-L25

import Definitions.hex_d9.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_SteinPf
import Definitions.hex_fe.hex_40.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPfGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.RelNormPf

theorem LateralTheory.E.RelNormPf.integral_res {X T : Scheme.{0}} (c : X ⟶ T) {W V : T.Opens} (h : W ≤ V) (b : Γ(X, c ⁻¹ᵁ V))
    (hb : (c.app V).hom.IsIntegralElem b) :
    (c.app W).hom.IsIntegralElem (X.presheaf.map (homOfLE (c.preimage_mono h)).op b) := by sorry
