-- Prove2me | Theorems.hex_eb.hex_93.Thm_GlobalTheory_ChernWeilLine_hasChernIntegral_ofDivisors
-- name    : GlobalTheory.ChernWeilLine.hasChernIntegral_ofDivisors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:47:18.376527+00:00
-- url     : https://prove2.me/theorems/eb935c05-8e92-5194-9a39-29ab8533a6a3
-- title:
--   Chern Weil Line: has Chern Integral of Divisors
-- statement:
--   The Chern Weil Line construction uses the has Chern Integral of Divisors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereIntersectionPolynomial.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereIntersectionPolynomial.lean#L21-L43

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_f1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameFormOfLeviCombinationStatement
import Definitions.hex_53.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopChartIndependentStatement
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialCombinationChartStatement
import Definitions.hex_93.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartIndependentDegreePotentialStatement
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGramStatement
import Definitions.hex_c6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereIntersectionPolynomial
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped Classical
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts
  GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.ChernWeilLine

theorem GlobalTheory.ChernWeilLine.hasChernIntegral_ofDivisors (hG : GlobalTheory.Published.GoodChernNumbers) {F : Type} [Field F] (σ : F →+* ℂ) (Y : Var F)
    {ι : Type} [Fintype ι] (Δ : ι → Y.Dv) (H : Mat (fun _ : ι => 1) Y.Fn → CxPts Y.str σ → Mat (fun _ : ι => 1) ℂ)
    (hH : IsMetricOn (ofDivisors Δ) ⊤ H) (t : ι → ℝ) :
    HasChernIntegral (ofDivisors Δ) ⊤ H ((∑ i, C (t i) * X (i, 1)) ^ Y.dim)
      (Y.interPoly Δ ((∑ i, C (t i) * X i) ^ Y.dim)) := by sorry
