-- Prove2me | Theorems.hex_df.hex_0d.Thm_P2M_GlobalTheory_CompanionTheory_HopfC_mk__comp_functor_664f8f91cac6
-- name    : P2M_GlobalTheory_CompanionTheory_HopfC_mk__comp_functor_664f8f91cac6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:10:50.372868+00:00
-- url     : https://prove2.me/theorems/df0d9cf6-f872-54ff-8302-84c1ca9b30a8
-- title:
--   P2 M Global Theory Companion Theory Hopf C mk  comp functor 664f8f91cac6: P2 M Global Theory Companion Theory Hopf C mk  comp functor 664f8f91cac6
-- statement:
--   The P2 M Global Theory Companion Theory Hopf C mk  comp functor 664f8f91cac6 construction uses the P2 M Global Theory Companion Theory Hopf C mk  comp functor 664f8f91cac6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeComparisonIndependentOfChoice.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeComparisonIndependentOfChoice.lean#L15-L19

import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_ed.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeComparisonIndependentOfChoice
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC

theorem P2M_GlobalTheory_CompanionTheory_HopfC_mk__comp_functor_664f8f91cac6 {C D : Type} [Category.{0} C] [Category.{0} D] (G : C ⥤ D) {T T' T'' : C}
    (φ : T ⟶ T') (ψ : T' ⟶ T'') :
    (ComposableArrows.mk₂ φ ψ ⋙ G : ComposableArrows D 2) = ComposableArrows.mk₂ (G.map φ) (G.map ψ) := by sorry

alias «GlobalTheory».«CompanionTheory».«HopfC».«mk₂_comp_functor» := P2M_GlobalTheory_CompanionTheory_HopfC_mk__comp_functor_664f8f91cac6
