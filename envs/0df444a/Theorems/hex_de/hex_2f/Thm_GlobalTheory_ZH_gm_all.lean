-- Prove2me | Theorems.hex_de.hex_2f.Thm_GlobalTheory_ZH_gm_all
-- name    : GlobalTheory.ZH.gm_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:01:05.082188+00:00
-- url     : https://prove2.me/theorems/de2f7029-aa48-5186-b8a9-bb91825e5633
-- title:
--   ZH: gm all
-- statement:
--   The ZH construction uses the gm all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/ShortSquareFormIff.lean#L223-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/ShortSquareFormIff.lean#L223-L230

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_2c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtDatumOfSplitTorusExtension
import Definitions.hex_45.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ShortSquareFormIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite

theorem GlobalTheory.ZH.gm_all (k : Type) [Field k] :
    ∃ (Φ : FibPre k) (q : QuadraticMap ℤ Φ.E.X ℝ) (J : Type) (_ : Fintype J) (cls : J → Φ.E.X)
      (F : J → (Φ.H 1).Sec) (π : Φ.Pol 81), Φ.Good 81 q cls F ∧ Fintype.card J = 81 ∧
        π.PB.g + Module.finrank ℤ Φ.E.X = 1 ∧ Big 1 81 19683 := by sorry
