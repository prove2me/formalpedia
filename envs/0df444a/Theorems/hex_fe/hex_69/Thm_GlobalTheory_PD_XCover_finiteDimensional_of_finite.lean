-- Prove2me | Theorems.hex_fe.hex_69.Thm_GlobalTheory_PD_XCover_finiteDimensional_of_finite
-- name    : GlobalTheory.PD.XCover.finiteDimensional_of_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:58:19.726613+00:00
-- url     : https://prove2.me/theorems/fe6906c0-cd83-5621-93f5-aaba52c882d2
-- title:
--   XCover: finite Dimensional of finite
-- statement:
--   The XCover construction uses the finite Dimensional of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilIntegralParahoricEquivariance.lean#L11-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilIntegralParahoricEquivariance.lean#L11-L50

import Mathlib
import Definitions.hex_f3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XMemOne
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_2b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilIntegralParahoricEquivariance
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PD.XCover
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.XCover

theorem GlobalTheory.PD.XCover.finiteDimensional_of_finite {A B F K : Type} [CommRing A] [CommRing B] [Field F] [Field K] [Algebra F K]
    (ψ : B →+* A) (hψ : ψ.Finite) (g : A →+* K) (hB : ∀ b, g (ψ b) ∈ Set.range (algebraMap F K))
    (hfr : ∀ x : K, ∃ a b : A, g b ≠ 0 ∧ x * g b = g a) : FiniteDimensional F K := by sorry
