-- Prove2me | Theorems.hex_de.hex_c0.Thm_PositivityTheory_Pf1_LocalLanglands_HeckeKernelConditions_eq_resWeil_of_agree
-- name    : PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.eq_resWeil_of_agree
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:53.235011+00:00
-- url     : https://prove2.me/theorems/dec06112-11b8-5de6-a016-5da8a6327e52
-- title:
--   Hecke Kernel Conditions: eq res Weil of agree
-- statement:
--   The Hecke Kernel Conditions construction uses the eq res Weil of agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/LaurentMonomialEqOneOfCircle.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/LaurentMonomialEqOneOfCircle.lean#L45-L47

import Definitions.hex_20.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCond
import Definitions.hex_43.hex_a5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondGlob
import Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupRestriction
import Definitions.hex_2a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilOfFixes
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_28.hex_c9.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsArch
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_37.hex_15.Def_GroundTheory_GlobalFields_TateThesis_EulerFactors
import Definitions.hex_cd.hex_fa.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_CompletionsOverBasisRepr
import Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_c5.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_LaurentMonomialEqOneOfCircle
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions
open GlobalTheory.WeilRestrict Polynomial
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
  {K L : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
  [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] [Algebra K L] [IsScalarTower K L Ω]
  {v : HeightOneSpectrum (𝓞 K)} {v' : HeightOneSpectrum (𝓞 L)}
omit [IsAlgClosure K Ω] [IsAlgClosure L Ω]

theorem PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.eq_resWeil_of_agree (h : IsPlaceOver A v) (h' : IsPlaceOver A v') {σ' : Weil h'} {σ : Weil h}
    (hσ : ∀ z : Ω, (σ : G K Ω) z = (σ' : G L Ω) z) : σ = resWeil h h' σ' := by sorry
