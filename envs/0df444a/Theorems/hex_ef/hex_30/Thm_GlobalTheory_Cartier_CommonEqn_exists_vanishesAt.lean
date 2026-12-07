-- Prove2me | Theorems.hex_ef.hex_30.Thm_GlobalTheory_Cartier_CommonEqn_exists_vanishesAt
-- name    : GlobalTheory.Cartier.CommonEqn.exists_vanishesAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:39:25.006952+00:00
-- url     : https://prove2.me/theorems/ef303198-9bda-5030-8945-e190864d052a
-- title:
--   Common Eqn: exists vanishes At
-- statement:
--   The Common Eqn construction uses the exists vanishes At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CartierLocalEquationCommon.lean#L65-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CartierLocalEquationCommon.lean#L65-L78

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CartierLocalEquationCommon
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Cartier.CommonEqn
variable {X : Scheme.{0}} [IsIntegral X]

theorem GlobalTheory.Cartier.CommonEqn.exists_vanishesAt [IsAffine X] {D : CartierDiv X} {x : X} {g : X.functionFieldˣ}
    (hg : D.IsEqn x g) {y : X} (hy : IsClosed ({y} : Set X)) (hxy : y ≠ x) :
    ∃ s : Γ(X, ⊤), x ∈ X.basicOpen s ∧
      D.VanishesAt y (fnOf ⊤ trivial s * (g : X.functionField)⁻¹) := by sorry
