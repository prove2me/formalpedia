-- Prove2me | Theorems.hex_f2.hex_62.Thm_GlobalTheory_FlagCell2_cellMap_image_eq
-- name    : GlobalTheory.FlagCell2.cellMap_image_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:02:11.428242+00:00
-- url     : https://prove2.me/theorems/f2622b88-d176-5323-af4e-d63afcc11cd1
-- title:
--   Flag Cell2: cell Map image eq
-- statement:
--   The Flag Cell2 construction uses the cell Map image eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCellCoordsBijectiveOntoChartProd.lean#L24-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCellCoordsBijectiveOntoChartProd.lean#L24-L62

import Mathlib
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_e8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackGramMatricesIndependentOfFrame
import Definitions.hex_14.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellPointsExistsUniqueUnitriangularStatement
import Definitions.hex_2a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenFlagBundleCellAndCoordsRegularStatement
import Definitions.hex_3a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellCoordsBijectiveOntoChartProd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCell2

theorem GlobalTheory.FlagCell2.cellMap_image_eq : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X Y : Var F) (ι : Type) [Fintype ι] (m : ι → ℕ) (E : Fr (ratOf X) m 0) (E' : Fr (ratOf Y) m m) (φ : X.Fn →ₐ[F] Y.Fn) (f : Y.X ⟶ X.X) (hf : f ≫ X.str = Y.str), Refines E E' φ f → ∀ (c : AlgChart X.str σ X.dim) (A : Mat m X.Fn) (u : Cell m → Y.Fn), InCell E E' φ f A u (genericPoint Y.X) → ∀ (n : ℕ) (ε : Fin n ≃ Fin X.dim ⊕ Cell m), IsOpen (cellSet E E' φ f hf c A u) ∧ Set.InjOn (cellMap ε f hf c u) (cellSet E E' φ f hf c A u) ∧ ∀ T : Set (CxPts X.str σ), T ⊆ c.e.source → (∀ x ∈ T, A ∈ E.S (under x)) → cellMap ε f hf c u '' (ptMap σ f hf ⁻¹' T ∩ cellSet E E' φ f hf c A u) = bsL ε ⁻¹' (c.e '' T) := by sorry
