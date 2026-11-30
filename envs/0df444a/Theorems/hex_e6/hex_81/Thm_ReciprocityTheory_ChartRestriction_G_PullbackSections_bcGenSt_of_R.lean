-- Prove2me | Theorems.hex_e6.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcGenSt_of_R
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.bcGenSt_of_R
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:37:58.67413+00:00
-- url     : https://prove2.me/theorems/e68135ad-edfd-5d33-b63d-bb2c2fd5db0e
-- title:
--   Pullback Sections: bc Gen St of R
-- statement:
--   The Pullback Sections construction uses the bc Gen St of R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/BcField.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/BcField.lean#L156-L158

import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)
variable {Xo c}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.bcGenSt_of_R (h : BcGenRSt Xo c) : BcGenSt Xo c := by sorry
