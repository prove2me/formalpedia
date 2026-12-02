-- Prove2me | Theorems.hex_ff.hex_60.Thm_GlobalTheory_Dict_VacNorm_exists_sympl_of_selfDual
-- name    : GlobalTheory.Dict.VacNorm.exists_sympl_of_selfDual
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:28:40.720605+00:00
-- url     : https://prove2.me/theorems/ff6044bd-5d4a-5ba1-9f51-d5ac71edf6e4
-- title:
--   Vac Norm: exists sympl of self Dual
-- statement:
--   The Vac Norm construction uses the exists sympl of self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsSymplOfSelfDual.lean#L21-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsSymplOfSelfDual.lean#L21-L98

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_75.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuumStatement
import Definitions.hex_37.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetHermitianFormAtFramePeriodCoordsOfUnitFrameStatement
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacNorm

theorem GlobalTheory.Dict.VacNorm.exists_sympl_of_selfDual {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {g : ℕ}
    (B : LinearMap.BilinForm ℚ V) (hB : ∀ u, B u u = 0) (hnd : B.Nondegenerate)
    (hV : Module.finrank ℚ V = 2 * g) (N : Submodule ℤ V) (hfg : N.FG)
    (hfull : ∀ v, ∃ k : ℤ, k ≠ 0 ∧ k • v ∈ N)
    (hN : ∀ x, x ∈ N ↔ ∀ y ∈ N, ∃ k : ℤ, B x y = k) :
    ∃ b : Fin g ⊕ Fin g → V, (∀ u, u ∈ N ↔ ∃ m : Fin g ⊕ Fin g → ℤ, u = ∑ j, m j • b j) ∧
      ∀ i j, B (b i) (b j) = -(omegaStd (Pi.single i 1) (Pi.single j 1) : ℤ) := by sorry
