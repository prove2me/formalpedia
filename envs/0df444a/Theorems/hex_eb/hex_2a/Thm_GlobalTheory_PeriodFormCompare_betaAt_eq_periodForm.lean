-- Prove2me | Theorems.hex_eb.hex_2a.Thm_GlobalTheory_PeriodFormCompare_betaAt_eq_periodForm
-- name    : GlobalTheory.PeriodFormCompare.betaAt_eq_periodForm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:53.092765+00:00
-- url     : https://prove2.me/theorems/eb2a2f73-e93e-5a00-865d-338db0ee0b34
-- title:
--   Period Form Compare: beta At eq period Form
-- statement:
--   The Period Form Compare construction uses the beta At eq period Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean#L175-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean#L175-L178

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
variable [IsLocalRing R] {C : Type} [NormedField C]

theorem GlobalTheory.PeriodFormCompare.betaAt_eq_periodForm {v : LatticeVal R ℝ} {f : R →+* C} {p : ℕ} (hv : ReadsAt v f p) {D : DegPre R}
    {a b : D.X} (ha : ∃ r, PsiCoord D a r ∧ f r ≠ 0) (hb : ∃ r, PsiCoord D b r ∧ f r ≠ 0)
    (hab : ∃ r, PsiCoord D (a + b) r ∧ f r ≠ 0) : betaAt D f p a b = periodForm v D a b := by sorry
