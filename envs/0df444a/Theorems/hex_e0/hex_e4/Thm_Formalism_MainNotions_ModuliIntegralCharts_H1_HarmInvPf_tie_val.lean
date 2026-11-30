-- Prove2me | Theorems.hex_e0.hex_e4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_HarmInvPf_tie_val
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.HarmInvPf.tie_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:26:11.535491+00:00
-- url     : https://prove2.me/theorems/e0e41aab-8158-53b6-9bc8-6afbc95037df
-- title:
--   Harm Inv Pf: tie val
-- statement:
--   The Harm Inv Pf construction uses the tie val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/HarmInvPf.lean#L36-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/HarmInvPf.lean#L36-L54

import Definitions.hex_96.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndVerb
import Definitions.hex_64.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpAct
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_7f.hex_cc.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvB
import Definitions.hex_5e.hex_fd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvC
import Definitions.hex_b1.hex_52.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvPf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  Formalism.L2.Pj CIndFrFix
open ReciprocityTheory.ChartRestriction.G.TB.LogPf (logOf)
open Formalism.MainNotions.ModuliIntegralCharts.H1.HarmInvPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {S : Type} [CommRing S] [Algebra c.F S] [Algebra ℚ S] {y : FrPt Xo c S}

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.HarmInvPf.tie_val (C : ChartAt Xo c y) (φ : Fin C.d → MvPowerSeries (Fin 1 × Fin (dL Dw)) S)
    (hφ : IsExpOf C.B.G.F C.uvec φ) (k : ℕ) {n : ℕ} (f : Fin n → MvPowerSeries (Fin 1 × Fin C.d) S)
    (P : MvPolynomial (LtN Dw n) c.F) :
    chartVal C k f P = ∑ m ∈ P.support, algebraMap c.F S (P.coeff m) *
      ∏ b, expVal (compL φ (f b * FB.expS S ((k : S) • C.B.hL S C.h H.w0))) (colOf m b) := by sorry
