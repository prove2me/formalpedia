-- Prove2me | Theorems.hex_e7.hex_86.Thm_GlobalTheory_PeriodFormCompare_betaP_eq
-- name    : GlobalTheory.PeriodFormCompare.betaP_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:56.55349+00:00
-- url     : https://prove2.me/theorems/e7860dca-2ad0-5153-b4d8-3a5186d39582
-- title:
--   Period Form Compare: beta P eq
-- statement:
--   The Period Form Compare construction uses the beta P eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean#L151-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean#L151-L155

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues
open GlobalTheory GlobalTheory.PeriodFormCompare
variable {R : Type} [CommRing R] [IsDomain R]
variable [IsDiscreteValuationRing R]

theorem GlobalTheory.PeriodFormCompare.betaP_eq {p : ℕ} (hp : IsOverPrime R p) {D : DegPre R} {a b : D.X} (ha : D.PsiIn a ⊤) (hb : D.PsiIn b ⊤)
    (hab : D.PsiIn (a + b) ⊤) : betaP D p a b = (periodForm_vp hp D a b : ℝ) := by sorry
