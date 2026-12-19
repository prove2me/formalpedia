-- Prove2me | Theorems.hex_e6.hex_3b.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_volOne
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.volOne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T01:00:16.978945+00:00
-- url     : https://prove2.me/theorems/e63b0b09-7ac7-5b84-8e3e-c60d47f90b97
-- title:
--   Invariant Submodule Monic Polynomial: vol One
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the vol One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/BorelHeckeBounds/HeckeShiftSums/VolOne.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/BorelHeckeBounds/HeckeShiftSums/VolOne.lean#L10-L26

import Definitions.hex_a9.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_Full
import Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
import Definitions.hex_ac.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_VolOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.IntegralApplyAeEq UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.K
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.volOne :
    ∀ {K : Type} [Field K] [NumberField K] (n r : ℕ), unipMeasure K n r (unipFundamentalDomain K n r) = 1 ∧ volN K = 1 ∧
      ∃ C : Set (UPos n r → 𝔸[K]), IsCompact C ∧ unipFundamentalDomain K n r ⊆ C ∧ ∀ X : UPos n r → 𝔸[K], ∃ ξ : unipLattice K n r, ξ.1 + X ∈ C := by sorry
