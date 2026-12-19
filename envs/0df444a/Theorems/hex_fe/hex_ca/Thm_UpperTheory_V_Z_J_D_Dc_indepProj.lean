-- Prove2me | Theorems.hex_fe.hex_ca.Thm_UpperTheory_V_Z_J_D_Dc_indepProj
-- name    : UpperTheory.V.Z.J.D.Dc.indepProj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:54:36.213872+00:00
-- url     : https://prove2.me/theorems/fecaf574-1e40-5d10-918d-e745ca88dda2
-- title:
--   Dc: indep Proj
-- statement:
--   The Dc construction uses the indep Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/DecompA.lean#L62-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/DecompA.lean#L62-L89

import Definitions.hex_4f.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_IsTheta
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_05.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsNondegenerateRightInvariantFormOfCompactQu
import Definitions.hex_2e.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UnitaryAdelicGroupTopology
import Definitions.hex_e7.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsCompactFundamentalSetUnitary
import Definitions.hex_f7.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsEquivariantProjectionsOfSumIrreducible
import Definitions.hex_97.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemISupAutomorphicRepsOfInvariantForm
import Definitions.hex_78.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_DecompA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.J UpperTheory.V.Z.J.D UpperTheory.V.Z.J.D.Dc

theorem UpperTheory.V.Z.J.D.Dc.indepProj {M J : Type} [AddCommGroup M] [Module ℂ M] [Fintype J] (σ : J → Submodule ℂ M) (h : iSupIndep σ) :
    ∃ P : J → ↥(⨆ j, σ j) →ₗ[ℂ] M, (∀ t φ, P t φ ∈ σ t) ∧ (∀ φ, ∑ t, P t φ = φ) ∧
      ∀ (x : J → M), (∀ j, x j ∈ σ j) → ∀ φ : ↥(⨆ j, σ j), (φ : M) = ∑ j, x j → ∀ t, P t φ = x t := by sorry
