-- Prove2me | Theorems.hex_fe.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Fan_DomZ_two_mul_map
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.DomZ.two_mul_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:20:50.776273+00:00
-- url     : https://prove2.me/theorems/fe8d7593-9e39-5f6f-8c1e-f6116ac3325d
-- title:
--   Dom Z: two mul map
-- statement:
--   The Dom Z construction uses the two mul map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/IntegerLatticeDominates.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/IntegerLatticeDominates.lean#L111-L116

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_32.hex_16.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_RatFormPosOfIntPos
import Definitions.hex_b4.hex_5e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IntegerLatticeDominates
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.DomZ
open Matrix
variable {X : Type} [AddCommGroup X] {n : ℕ} (b : Module.Basis (Fin n) ℤ X)

theorem GlobalTheory.CompanionTheory.Ar.Fan.DomZ.two_mul_map (L : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) {β : LinearMap.BilinForm ℤ X}
    (hβ : ∀ y z, β y z = β z y) : 2 * L β = ∑ i, ∑ j, L (elemForm b i j) * β (b i) (b j) := by sorry
