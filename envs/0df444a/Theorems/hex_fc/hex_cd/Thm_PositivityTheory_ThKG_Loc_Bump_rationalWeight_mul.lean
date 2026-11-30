-- Prove2me | Theorems.hex_fc.hex_cd.Thm_PositivityTheory_ThKG_Loc_Bump_rationalWeight_mul
-- name    : PositivityTheory.ThKG.Loc.Bump.rationalWeight_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T09:04:40.313769+00:00
-- url     : https://prove2.me/theorems/fccdebad-7b07-49ba-99cd-ba82bb61a3d0
-- title:
--   Bump: rational Weight mul
-- statement:
--   The Bump construction uses the rational Weight mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/IntegrableConjPowGaussian.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/IntegrableConjPowGaussian.lean#L109-L112

import Definitions.hex_53.hex_79.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ExistsDensity
import Definitions.hex_42.hex_99.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplexFourier
import Definitions.hex_11.hex_d1.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_IntegrableConjPowGaussian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι]

theorem PositivityTheory.ThKG.Loc.Bump.rationalWeight_mul (κ : ι → ℕ) (e : ℕ) (x y : ι → ℂ) : r0 κ e (x * y) = r0 κ e x * r0 κ e y := by sorry
