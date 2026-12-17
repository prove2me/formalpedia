-- Prove2me | Theorems.hex_f5.hex_56.Thm_GlobalTheory_T_isotropicDual_family_linearIndependent_rank_eq_two_mul
-- name    : GlobalTheory.T.isotropicDual_family_linearIndependent_rank_eq_two_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:53:39.750287+00:00
-- url     : https://prove2.me/theorems/f55607d0-3a8f-5785-9ae6-d80fb9a93084
-- title:
--   T: isotropic Dual family linear Independent rank eq two mul
-- statement:
--   The T construction uses the isotropic Dual family linear Independent rank eq two mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsotropicDualFamilyLinearIndependentRankEqTwoMulStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsotropicDualFamilyLinearIndependentRankEqTwoMulStatement.lean#L12-L13

import Mathlib
import Definitions.hex_fa.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicDualFamilyLinearIndependentRankEqTwoMul
import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicDualFamilyLinearIndependentRankEqTwoMulStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isotropicDual_family_linearIndependent_rank_eq_two_mul : ∀ (r d : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) (e f : Fin d → Fin r → ℝ), (∀ i j, e i ⬝ᵥ M *ᵥ e j = 0) → (∀ i j, f i ⬝ᵥ M *ᵥ e j = if i = j then 1 else 0) → Submodule.span ℝ (Set.range (Sum.elim e f)) = ⊤ → LinearIndependent ℝ (Sum.elim e f) ∧ r = 2 * d := by sorry
