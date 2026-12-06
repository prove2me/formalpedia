-- Prove2me | Theorems.hex_f4.hex_37.Thm_GlobalTheory_T_reduced_special_fibre_global_field
-- name    : GlobalTheory.T.reduced_special_fibre_global_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:10:26.393678+00:00
-- url     : https://prove2.me/theorems/f4373b90-e8ab-5a35-92e2-5eda8b8bcdf5
-- title:
--   T: reduced special fibre global field
-- statement:
--   The T construction uses the reduced special fibre global field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedSpecialFibreGlobalFieldStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedSpecialFibreGlobalFieldStatement.lean#L10-L13

import Mathlib
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedSpecialFibreGlobalField
import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_a5.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedSpecialFibreGlobalFieldStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reduced_special_fibre_global_field : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (Z : Scheme.{0}) (f : Z ⟶ Spec (.of O)), IsProper f → ConnectedSpace (specialFibre f) →
  IsField Γ(reducedSpecialFibre f, ⊤) := by sorry
