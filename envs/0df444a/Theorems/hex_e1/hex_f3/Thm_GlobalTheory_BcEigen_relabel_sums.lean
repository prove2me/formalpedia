-- Prove2me | Theorems.hex_e1.hex_f3.Thm_GlobalTheory_BcEigen_relabel_sums
-- name    : GlobalTheory.BcEigen.relabel_sums
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:41:39.590739+00:00
-- url     : https://prove2.me/theorems/e1f3d2cc-aaf4-56d0-8c66-d7dd129023a4
-- title:
--   Bc Eigen: relabel sums
-- statement:
--   The Bc Eigen construction uses the relabel sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelabelRootPowerSumAndSigns.lean#L61-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelabelRootPowerSumAndSigns.lean#L61-L92

import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootIdx
import Definitions.hex_56.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelabelRootPowerSumAndSigns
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BcEigen
open GlobalTheory.FlagPoly

theorem GlobalTheory.BcEigen.relabel_sums : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ), j ≤ N →
    rename (rootIdx ι N j) (∑ τ, pSum τ 2 : Pol ι N) = sq2 (rkB ι N j) ∧
    rename (rootIdx ι N j) (lamA ι N j) = linE (rkB ι N j) lamSign ∧
    ∀ al be : ℝ, rename (rootIdx ι N j) (invForm j (fun _ : ι => al) (fun _ => be) : Pol ι N) =
      ∑ a, C (cond a.2 al be) * eSum (rkB ι N j) a := by sorry
