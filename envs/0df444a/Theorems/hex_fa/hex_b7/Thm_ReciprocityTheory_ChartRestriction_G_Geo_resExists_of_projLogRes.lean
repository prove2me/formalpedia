-- Prove2me | Theorems.hex_fa.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resExists_of_projLogRes
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.resExists_of_projLogRes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:18:42.730086+00:00
-- url     : https://prove2.me/theorems/fab74737-98f2-5221-83f2-7e918dd95b6d
-- title:
--   Geo: res Exists of proj Log Res
-- statement:
--   The Geo construction uses the res Exists of proj Log Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/InterResExists.lean#L16-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/InterResExists.lean#L16-L85

import Definitions.hex_04.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterAlgRes
import Definitions.hex_db.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterMinor
import Definitions.hex_77.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_SchemeRes
import Definitions.hex_34.hex_e9.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChart
import Definitions.hex_f3.hex_da.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjLogResCOfCR
import Definitions.hex_76.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterResExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial

theorem ReciprocityTheory.ChartRestriction.G.Geo.resExists_of_projLogRes (hL : ReciprocityTheory.AnForm.R.ProjLogResC) (hQ : ReciprocityTheory.AnForm.R.FinalTheorems.FinTypeQE)
    (h1 : PCRadicalStatement) (h2 : PCEquidimStatement) (h3 : PCMinContractStatement)
    (h4 : JacNotInPStatement) (h5 : PCContractStatement) : ResExistsStatement := by sorry
