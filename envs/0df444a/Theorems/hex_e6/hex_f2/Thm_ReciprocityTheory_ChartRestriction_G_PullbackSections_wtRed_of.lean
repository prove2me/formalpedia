-- Prove2me | Theorems.hex_e6.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtRed_of
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.wtRed_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:07:53.147143+00:00
-- url     : https://prove2.me/theorems/e6f2861c-29ca-540e-a174-ddc85c270919
-- title:
--   Pullback Sections: wt Red of
-- statement:
--   The Pullback Sections construction uses the wt Red of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/WtRedPf.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/WtRedPf.lean#L18-L47

import Definitions.hex_c9.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_EvNatPf
import Definitions.hex_27.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThValDescIn
import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_24.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtRedPf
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l) (c : Coeff l)

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.wtRed_of (hWD : EvalWD (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z))
    (hA : AllTest Xo c) (hW : WtField Xo c) (hB : FrBCFieldSt Xo c) : WtRed Xo c := by sorry
