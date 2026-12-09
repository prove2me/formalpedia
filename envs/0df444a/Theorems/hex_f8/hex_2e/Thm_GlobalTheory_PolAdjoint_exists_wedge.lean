-- Prove2me | Theorems.hex_f8.hex_2e.Thm_GlobalTheory_PolAdjoint_exists_wedge
-- name    : GlobalTheory.PolAdjoint.exists_wedge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:36:13.068613+00:00
-- url     : https://prove2.me/theorems/f82e183d-3e9e-5651-9a43-819416bd7678
-- title:
--   Pol Adjoint: exists wedge
-- statement:
--   The Pol Adjoint construction uses the exists wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationCrystalFormAdjointConjAction.lean#L172-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationCrystalFormAdjointConjAction.lean#L172-L179

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeOrdVpBaseChangeOfNeBot
import Definitions.hex_60.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationCrystalFormAdjointConjAction
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory GlobalTheory.DeRham GlobalTheory.Cris
open ReciprocityTheory.ChartRestriction.G.Semi MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CatCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolAdjoint

theorem GlobalTheory.PolAdjoint.exists_wedge {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (X Y : M →ₗ[R] R) :
    ∃ Λ : ⋀[R]^2 M →ₗ[R] R, ∀ c d, Λ (exteriorPower.ιMulti R 2 ![c, d]) = X c * Y d - X d * Y c := by sorry
