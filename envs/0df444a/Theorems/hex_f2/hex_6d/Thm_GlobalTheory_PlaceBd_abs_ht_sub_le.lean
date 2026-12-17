-- Prove2me | Theorems.hex_f2.hex_6d.Thm_GlobalTheory_PlaceBd_abs_ht_sub_le
-- name    : GlobalTheory.PlaceBd.abs_ht_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:59:56.634748+00:00
-- url     : https://prove2.me/theorems/f26d49b6-137c-5ed8-9eaa-51dfc881ddf2
-- title:
--   Place Bd: abs ht sub le
-- statement:
--   The Place Bd construction uses the abs ht sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLgOfDetSymSubLe.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLgOfDetSymSubLe.lean#L19-L25

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_fa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSetBLogDivLe
import Definitions.hex_49.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightComparisonLocalGreenStatement
import Definitions.hex_7e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBoundStatement
import Definitions.hex_ff.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumValuationLogLeLogDiscriminantStatement
import Definitions.hex_a3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLeStatement
import Definitions.hex_9a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfDetSymSubLe
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier AlgebraicGeometry CategoryTheory
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.PlaceBd

theorem GlobalTheory.PlaceBd.abs_ht_sub_le {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} (A : Adl C Y)
    (g : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ) (x : Y.X) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : HeightOneSpectrum (𝓞 F) → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hS : ∀ v ∉ S, ∀ e y, A.lg v e y = g v e y) (hb : ∀ v e y, |A.lg v e y - g v e y| ≤ b v)
    (hsum : ∑ v ∈ S, b v ≤ ((A.n : ℕ) : ℝ) * (Module.finrank ℚ F : ℝ) * K) :
    |A.ht x - ({ A with lg := g } : Adl C Y).ht x| ≤ K := by sorry
