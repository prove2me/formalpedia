-- Prove2me | Theorems.hex_db.hex_9a.Thm_GlobalTheory_PerCmp_exists_symplectic_basis_coords
-- name    : GlobalTheory.PerCmp.exists_symplectic_basis_coords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:31:19.160167+00:00
-- url     : https://prove2.me/theorems/db9a7f54-9538-54de-a287-4599bb9a618d
-- title:
--   Per Cmp: exists symplectic basis coords
-- statement:
--   The Per Cmp construction uses the exists symplectic basis coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianFormPositiveLogChart.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianFormPositiveLogChart.lean#L21-L33

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_d9.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormPeriodsAlternatingNondegRankEqTwoMul
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLagrangianDualPairInCoisotropic
import Definitions.hex_fa.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicDualFamilyLinearIndependentRankEqTwoMul
import Definitions.hex_f8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfRealIndependentIsotropicHermitian
import Definitions.hex_96.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannRelationsPeriodMatrixHermitian
import Definitions.hex_f0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodMatrixPolynomialGrowthPuncturedPolydisc
import Definitions.hex_3c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog
import Definitions.hex_3d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImaginaryPeriodLowerBoundLogStatement
import Definitions.hex_49.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicPeriodMatrixStatement
import Definitions.hex_35.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormPeriodLowerBoundStatement
import Definitions.hex_4b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientBoundPeriodBasisStatement
import Definitions.hex_86.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormPositiveLogChart
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder
open GlobalTheory GlobalTheory.PerCmp

theorem GlobalTheory.PerCmp.exists_symplectic_basis_coords : ∀ (g r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ), Mᵀ = -M → M.det ≠ 0 → r = 2 * g → ∃ (e f : Fin g → Fin r → ℝ) (P Q : Fin r → Fin g → ℝ), (∀ i j, e i ⬝ᵥ M *ᵥ e j = 0) ∧ (∀ i j, f i ⬝ᵥ M *ᵥ e j = if i = j then 1 else 0) ∧ LinearIndependent ℝ e ∧ ∀ m, (Pi.single m 1 : Fin r → ℝ) = ∑ k, P m k • e k + ∑ k, Q m k • f k := by sorry
