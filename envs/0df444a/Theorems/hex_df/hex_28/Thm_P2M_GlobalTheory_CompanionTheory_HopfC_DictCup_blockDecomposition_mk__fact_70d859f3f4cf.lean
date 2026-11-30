-- Prove2me | Theorems.hex_df.hex_28.Thm_P2M_GlobalTheory_CompanionTheory_HopfC_DictCup_blockDecomposition_mk__fact_70d859f3f4cf
-- name    : P2M_GlobalTheory_CompanionTheory_HopfC_DictCup_blockDecomposition_mk__fact_70d859f3f4cf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:08:12.537922+00:00
-- url     : https://prove2.me/theorems/df2829be-b459-5831-b2ca-c5c764aa9fea
-- title:
--   P2 M Global Theory Companion Theory Hopf C Dict Cup block Decomposition mk  fact 70d859f3f4cf: P2 M Global Theory Companion Theory Hopf C Dict Cup block Decomposition mk  fact 70d859f3f4cf
-- statement:
--   The P2 M Global Theory Companion Theory Hopf C Dict Cup block Decomposition mk  fact 70d859f3f4cf construction uses the P2 M Global Theory Companion Theory Hopf C Dict Cup block Decomposition mk  fact 70d859f3f4cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupProductCompatibleWithComparison.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupProductCompatibleWithComparison.lean#L21-L24

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_d1.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupProductCompatibleWithComparison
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.DictCup
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R}

theorem P2M_GlobalTheory_CompanionTheory_HopfC_DictCup_blockDecomposition_mk__fact_70d859f3f4cf {T T' T'' : C} (φ : T ⟶ T') (ψ : T' ⟶ T'') (h : (0 : Fin 3) ⟶ 1) :
    (ComposableArrows.mk₂ φ ψ).map h = φ := by sorry

alias «GlobalTheory».«CompanionTheory».«HopfC».«DictCup».«blockDecomposition_mk₂_fact» := P2M_GlobalTheory_CompanionTheory_HopfC_DictCup_blockDecomposition_mk__fact_70d859f3f4cf
