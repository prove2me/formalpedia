-- Prove2me | Theorems.hex_ec.hex_da.Thm_GlobalTheory_T_relabel_fibre_point_vandermonde_product
-- name    : GlobalTheory.T.relabel_fibre_point_vandermonde_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:35:51.839715+00:00
-- url     : https://prove2.me/theorems/ecdad0d4-c9ba-5ab3-9ab1-6e5139e7eb7b
-- title:
--   T: relabel fibre point vandermonde product
-- statement:
--   The T construction uses the relabel fibre point vandermonde product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelabelFibrePointVandermondeProduct.lean#L129-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelabelFibrePointVandermondeProduct.lean#L129-L132

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootIdx
import Definitions.hex_fd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelabelFibrePointVandermondeProduct
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR
open GlobalTheory.BcEigen

theorem GlobalTheory.T.relabel_fibre_point_vandermonde_product : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ), j ≤ N →
    rename (rootIdx ι N j) (fibPt ι N j) = ∏ a, monPt (rkB ι N j) a ∧
    rename (rootIdx ι N j) (vdmCl ι N j) = ∏ a, (C ((rkB ι N j a).factorial : ℝ)⁻¹ * vdm (rkB ι N j) a) := by sorry
