-- Prove2me | Theorems.hex_fb.hex_3b.Thm_GlobalTheory_CovHtCmp_inf_bound
-- name    : GlobalTheory.CovHtCmp.inf_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:51:39.893551+00:00
-- url     : https://prove2.me/theorems/fb3bde40-8ff7-5e70-b5d1-d72d99e1f763
-- title:
--   Cov Ht Cmp: inf bound
-- statement:
--   The Cov Ht Cmp construction uses the inf bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbsEntrySumNonneg.lean#L199-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbsEntrySumNonneg.lean#L199-L219

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_2d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEltPrescribedValuationsBalancedArchimedeanStatement
import Definitions.hex_06.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightAbsEntrySumNonneg
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.CovHtCmp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
variable {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r}

theorem GlobalTheory.CovHtCmp.inf_bound {a b n s t T : ℝ} {B : ℝ≥0∞} {k : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n)
    (h1 : ENNReal.ofReal a ^ 2 ≤ ENNReal.ofReal (Real.exp (2 * (8 : ℕ) * s)) * B ^ 8)
    (h2 : b ≤ Real.exp ((8 * k : ℕ) * t)) (h3 : Real.log n ≤ (8 * k : ℕ) * (T - t - s)) :
    ENNReal.ofReal (n * (a ^ k * b)) ^ 2 ≤ ENNReal.ofReal (Real.exp (2 * (8 * k : ℕ) * T)) * B ^ (8 * k) := by sorry
