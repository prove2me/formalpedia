-- Prove2me | Theorems.hex_f1.hex_08.Thm_GlobalTheory_CovHtCmp_fin_bound
-- name    : GlobalTheory.CovHtCmp.fin_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:48:53.256509+00:00
-- url     : https://prove2.me/theorems/f1088d4d-18c8-588f-b8a4-4f84049cc238
-- title:
--   Cov Ht Cmp: fin bound
-- statement:
--   The Cov Ht Cmp construction uses the fin bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbsEntrySumNonneg.lean#L166-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbsEntrySumNonneg.lean#L166-L197

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_2d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEltPrescribedValuationsBalancedArchimedeanStatement
import Definitions.hex_06.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightAbsEntrySumNonneg
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.CovHtCmp.fin_bound {Z : Comp Xo c} {G G' : WTZ E} {θ : Rul Xo c} {e : HeightOneSpectrum (𝓞 c.F) →₀ ℝ}
    (hN : NoBase U Z G) (hF : FinBd U Z G 8 θ e) {f : Rul Xo c} (hf : f ∈ cuspOn U Z G')
    {la : HeightOneSpectrum (𝓞 c.F)} {v : Rul Xo c → EReal} (hv : v ∈ (recVals Xo c).1 la) {k : ℕ} {α : c.F}
    (hα : α ≠ 0) {b : ℝ} (hb : ((-b : ℝ) : EReal) ≤ v f) (ha : ((8 * k : ℕ) : ℝ) * e la + b ≤ vLa la α) :
    ((8 * k : ℕ) : EReal) * depthOn U Z G v ≤ v (α • (θ ^ k * f)) := by sorry
