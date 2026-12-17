-- Prove2me | Theorems.hex_e8.hex_5a.Thm_GlobalTheory_ArLieBase_MaxMinor_charpoly_of_sq_eq_smul
-- name    : GlobalTheory.ArLieBase.MaxMinor.charpoly_of_sq_eq_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:44:05.214473+00:00
-- url     : https://prove2.me/theorems/e85a3f1f-a353-5735-bd1f-c1cdd7d50b6e
-- title:
--   Max Minor: charpoly of sq eq smul
-- statement:
--   The Max Minor construction uses the charpoly of sq eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveModuleRankGenericSpread.lean#L14-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveModuleRankGenericSpread.lean#L14-L60

import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveModuleRankGenericSpread
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArLieBase GlobalTheory.ArLieBase.MaxMinor
open Matrix Polynomial

theorem GlobalTheory.ArLieBase.MaxMinor.charpoly_of_sq_eq_smul : ∀ (K : Type) [Field K] (g r : ℕ) (D : K) (P : Matrix (Fin g) (Fin g) K),
    D ≠ 0 → P * P = D • P → P.rank = r →
      P.charpoly = Polynomial.X ^ (g - r) * (Polynomial.X - Polynomial.C D) ^ r := by sorry
