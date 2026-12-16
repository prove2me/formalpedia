-- Prove2me | Theorems.hex_e6.hex_65.Thm_GlobalTheory_CompanionTheory_PerfVB_vb_pure
-- name    : GlobalTheory.CompanionTheory.PerfVB.vb_pure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:45:52.336838+00:00
-- url     : https://prove2.me/theorems/e6656553-461c-5fbd-a3d8-c119c6542a2f
-- title:
--   Perf VB: vb pure
-- statement:
--   The Perf VB construction uses the vb pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VbOfEquiv.lean#L36-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VbOfEquiv.lean#L36-L62

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_78.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftSemiTmul
import Definitions.hex_11.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSplittingGlobalGeneralizedInverseStatement
import Definitions.hex_a1.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmallLiftBaseChangeLocalStatement
import Definitions.hex_b1.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGeneralizedInverseOfUnitKernelStatement
import Definitions.hex_b1.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitComplexHomotopyDataStatement
import Definitions.hex_a5.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomotopyDataCohomologyBaseChangeStatement
import Definitions.hex_3a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantFibreRankStalkRankStatement
import Definitions.hex_28.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModelComplexUnitElementStatement
import Definitions.hex_fd.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComparisonMapsBijectiveFiniteStatement
import Definitions.hex_4e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModelComparisonDegreeOneBijectiveStatement
import Definitions.hex_61.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModelSteinOfComparisonStatement
import Definitions.hex_8b.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BaseChangeMapCompositionStatement
import Definitions.hex_99.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BaseChangeMapIdentityStatement
import Definitions.hex_dc.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComparisonDegreeOneTowerFormulaStatement
import Definitions.hex_da.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralizedInverseOfLiftLocalStatement
import Definitions.hex_ae.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VbOfEquiv
import Theorems.hex_2c.hex_31.Thm_GlobalTheory_DeRham_IsKSValue_baseChange
import Theorems.hex_f9.hex_96.Thm_GlobalTheory_DeRham_IsLieImage_baseChange
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_4d.hex_b7.Thm_GlobalTheory_FlagTan_IsDef_baseChange
import Theorems.hex_55.hex_08.Thm_GlobalTheory_FlagTan_IsJacOrd_baseChange
import Theorems.hex_bd.hex_4b.Thm_GlobalTheory_FlagTan_IsJacVal_baseChange
import Theorems.hex_88.hex_09.Thm_GlobalTheory_FlagTan_IsKS_baseChange
import Theorems.hex_6a.hex_0f.Thm_GlobalTheory_FlagTan_IsShift_baseChange
import Theorems.hex_56.hex_dd.Thm_GlobalTheory_FlagTan_IsTanFrame_baseChange
import Theorems.hex_28.hex_13.Thm_GlobalTheory_FlagTan_IsVert_baseChange
import Theorems.hex_83.hex_73.Thm_GlobalTheory_FlagTan_IsWedgeOrd_baseChange
import Theorems.hex_18.hex_95.Thm_GlobalTheory_FlagTan_IsWedgeVal_baseChange
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.PerfVB
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfVB

theorem GlobalTheory.CompanionTheory.PerfVB.vb_pure {R P₀ P₁ P₂ : Type} [CommRing R] [AddCommGroup P₀] [AddCommGroup P₁]
    [AddCommGroup P₂] [Module R P₀] [Module R P₁] [Module R P₂] [Module.Finite R P₀]
    [Module.Projective R P₀] [Module.Finite R P₁] [Module.Projective R P₁] [Module.Finite R P₂]
    [Module.Projective R P₂] (a₀ : P₀ →ₗ[R] P₁) (a₁ : P₁ →ₗ[R] P₂) (hc : a₁ ∘ₗ a₀ = 0) (g : ℕ)
    (e : P₀) (he : a₀ e = 0)
    (hE : ∀ (k : Type) [Field k] [Algebra R k] (x : k ⊗[R] P₀), a₀.lTensor k x = 0 →
      ∃ c : k, x = c • ((1 : k) ⊗ₜ[R] e))
    (hG : ∀ (k : Type) [Field k] [Algebra R k],
      Module.finrank k (Hc (a₀.baseChange k) (a₁.baseChange k)) = g)
    (hL : SmallLift a₀ a₁) : VB R (Hc (a₀.baseChange R) (a₁.baseChange R)) g := by sorry
