-- Prove2me | Theorems.hex_f2.hex_9b.Thm_GlobalTheory_UPel_HT_RepFam_smoothOfRelativeDimension
-- name    : GlobalTheory.UPel.HT.RepFam.smoothOfRelativeDimension
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T05:45:14.243485+00:00
-- url     : https://prove2.me/theorems/f29be2d2-10ca-5059-a1f2-ad5401e1c9f3
-- title:
--   Rep Fam: smooth Of Relative Dimension
-- statement:
--   The Rep Fam construction uses the smooth Of Relative Dimension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOfRelativeDimension.lean#L15-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOfRelativeDimension.lean#L15-L37

import Mathlib
import Definitions.hex_4b.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRepFam
import Definitions.hex_35.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFormallySmoothSquareZeroLiftStatement
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfArtinianSquareZeroLiftingNoetherianBaseStatement
import Definitions.hex_3f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfUniversalFirstOrderTaStatement
import Definitions.hex_77.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectPullbackCompStatement
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_cf.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackStatement
import Definitions.hex_71.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalTangentHarrisTaylorRepresentingFaStatement
import Definitions.hex_38.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimension
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_CM_TenDim_smoothOfRelativeDimension
import Theorems.hex_dc.hex_e1.Thm_GlobalTheory_FlagBundle_AffCover_smoothOfRelativeDimension
import Theorems.hex_f7.hex_3f.Thm_GlobalTheory_SiegDim_smoothOfRelativeDimension
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT

theorem GlobalTheory.UPel.HT.RepFam.smoothOfRelativeDimension : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → ∀ F : RepFam b N, IsQProjOver F.s → SmoothOfRelativeDimension (D.a * (D.n - 1)) F.s := by sorry
