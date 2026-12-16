-- Prove2me | Theorems.hex_db.hex_f3.Thm_GlobalTheory_GVecAt_scalar
-- name    : GlobalTheory.GVecAt.scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:26:52.21218+00:00
-- url     : https://prove2.me/theorems/dbf353f7-5510-5c6b-9f47-68dd59e8cd65
-- title:
--   GVec At: scalar
-- statement:
--   The GVec At construction uses the scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsNonzeroLocalScalars.lean#L101-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsNonzeroLocalScalars.lean#L101-L101

import Mathlib
import Definitions.hex_5e.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QLev
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_cc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmPureTensorOComb
import Definitions.hex_6a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentDataChainStepStatement
import Definitions.hex_25.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentDataTopStepStatement
import Definitions.hex_fa.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeVacuumCombinationsDifferByScalarStatement
import Definitions.hex_01.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNonzeroLocalScalars
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_b5.hex_08.Thm_Formalism_G0_TopsWeightFunctionBounds_comb
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.LocMod GlobalTheory.MiS ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Fam
noncomputable section
open GlobalTheory GlobalTheory.GVecAt

theorem GlobalTheory.GVecAt.scalar : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (M N : GlobalTheory.FinPl.Lat S) (M' N' : GlobalTheory.FinPl.Lat T) (Q : Finset (GlobalTheory.FinPl.Pl D)) (o o' : WO S T →₀ ℂ) (g₀ : WO S T → ℂ), IsStdChar D ψ (-1) → IsSelfDualC S M → IsSelfDualC T M' → IsSelfDualC S N → IsSelfDualC T N' → GlobalTheory.FinPl.CombAt (· ∈ Q) o → GlobalTheory.FinPl.CombAt (· ∈ Q) o' → GlobalTheory.FinPl.Vac ψ S T M M' (· ∈ Q) g₀ → GlobalTheory.FinPl.Vac ψ S T N N' (· ∈ Q) (comb ψ S T o g₀) → GlobalTheory.FinPl.Vac ψ S T N N' (· ∈ Q) (comb ψ S T o' g₀) → comb ψ S T o' g₀ ≠ 0 → ∃ c : ℂ, comb ψ S T o g₀ = c • comb ψ S T o' g₀ := by sorry
