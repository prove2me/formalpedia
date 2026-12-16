-- Prove2me | Theorems.hex_df.hex_ec.Thm_GlobalTheory_Poinc_OrbTrace_norm_prod_sub_le
-- name    : GlobalTheory.Poinc.OrbTrace.norm_prod_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:56:56.377293+00:00
-- url     : https://prove2.me/theorems/dfec4c3e-f166-5f57-8c9c-035f7a0b253d
-- title:
--   Orb Trace: norm prod sub le
-- statement:
--   The Orb Trace construction uses the norm prod sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApproxOrbitSumsOfGaloisClassSums.lean#L194-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApproxOrbitSumsOfGaloisClassSums.lean#L194-L212

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_0f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonal
import Definitions.hex_d8.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_FinitePosDefFormSublevel
import Definitions.hex_0c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSums
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.OrbTrace
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.Poinc.OrbTrace.norm_prod_sub_le {ι : Type} (s : Finset ι) (a b : ι → K) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ ≤ ε) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ε := by sorry
