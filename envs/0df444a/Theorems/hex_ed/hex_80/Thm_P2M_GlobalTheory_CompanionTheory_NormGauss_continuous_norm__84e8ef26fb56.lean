-- Prove2me | Theorems.hex_ed.hex_80.Thm_P2M_GlobalTheory_CompanionTheory_NormGauss_continuous_norm__84e8ef26fb56
-- name    : P2M_GlobalTheory_CompanionTheory_NormGauss_continuous_norm__84e8ef26fb56
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:40:45.394306+00:00
-- url     : https://prove2.me/theorems/ed80303b-d90f-588e-b897-faa8d52f4a82
-- title:
--   P2 M Global Theory Companion Theory Norm Gauss continuous norm  84e8ef26fb56: P2 M Global Theory Companion Theory Norm Gauss continuous norm  84e8ef26fb56
-- statement:
--   The P2 M Global Theory Companion Theory Norm Gauss continuous norm  84e8ef26fb56 construction uses the P2 M Global Theory Companion Theory Norm Gauss continuous norm  84e8ef26fb56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulIntInd.lean#L162-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulIntInd.lean#L162-L194

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormGauss
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [hE : Fact (Module.finrank F E = 2)]

theorem P2M_GlobalTheory_CompanionTheory_NormGauss_continuous_norm__84e8ef26fb56 (h1 : ord (algebraMap F E (unifUnit F : F)) = 1) :
    Continuous (Algebra.norm F : E → F) := by sorry

alias «GlobalTheory».«CompanionTheory».«NormGauss».«continuous_norm'» := P2M_GlobalTheory_CompanionTheory_NormGauss_continuous_norm__84e8ef26fb56
