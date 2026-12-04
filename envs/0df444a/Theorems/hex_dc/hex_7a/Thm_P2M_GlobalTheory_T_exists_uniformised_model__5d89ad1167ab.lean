-- Prove2me | Theorems.hex_dc.hex_7a.Thm_P2M_GlobalTheory_T_exists_uniformised_model__5d89ad1167ab
-- name    : P2M_GlobalTheory_T_exists_uniformised_model__5d89ad1167ab
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:31.40885+00:00
-- url     : https://prove2.me/theorems/dc7ad444-4e6f-51af-b338-611ec0b86f65
-- title:
--   P2 M Global Theory T exists uniformised model  5d89ad1167ab: P2 M Global Theory T exists uniformised model  5d89ad1167ab
-- statement:
--   The P2 M Global Theory T exists uniformised model  5d89ad1167ab construction uses the P2 M Global Theory T exists uniformised model  5d89ad1167ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsUniformisedModelStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsUniformisedModelStatement.lean#L13-L14

import Mathlib
import Definitions.hex_3d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisedModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_48.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisedModelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_uniformised_model__5d89ad1167ab : GlobalTheory.Published.SemistableReductionSt → ThmUSt → PolBaseChangeSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (Fs : Finset (PadicAlgCl p)), ∃ u : ρ.UTest p y₀, ∀ x ∈ Fs, x ∈ Set.range (algebraMap (FractionRing u.V) (PadicAlgCl p)) := by sorry

alias «GlobalTheory».«T».«exists_uniformised_model'» := P2M_GlobalTheory_T_exists_uniformised_model__5d89ad1167ab
