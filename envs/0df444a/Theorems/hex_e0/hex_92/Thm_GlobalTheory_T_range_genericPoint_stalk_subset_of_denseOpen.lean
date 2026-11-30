-- Prove2me | Theorems.hex_e0.hex_92.Thm_GlobalTheory_T_range_genericPoint_stalk_subset_of_denseOpen
-- name    : GlobalTheory.T.range_genericPoint_stalk_subset_of_denseOpen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:34:13.674574+00:00
-- url     : https://prove2.me/theorems/e092fa8b-73c0-41db-88c1-d19abba1c8ca
-- title:
--   T: range generic Point stalk subset of dense Open
-- statement:
--   The T construction uses the range generic Point stalk subset of dense Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RangeGenericPointStalkSubsetOfDenseOpenStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RangeGenericPointStalkSubsetOfDenseOpenStatement.lean#L9-L10

import Mathlib
import Definitions.hex_a0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeGenericPointStalkSubsetOfDenseOpen
import Mathlib
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_33.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeGenericPointStalkSubsetOfDenseOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.range_genericPoint_stalk_subset_of_denseOpen : ∀ {U S : Scheme.{0}} [GlobalTheory.IsNormalScheme S] [IsLocallyNoetherian S] (j : U ⟶ S) [IsOpenImmersion j], Dense (Set.range j) → ∀ s : S, Set.range (ReciprocityTheory.ChartRestriction.G.Out.jK (S.presheaf.stalk s) ≫ S.fromSpecStalk s) ⊆ Set.range j := by sorry
