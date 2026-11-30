-- Prove2me | Theorems.hex_ff.hex_e4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_bs_apply
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.bs_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:05:32.579403+00:00
-- url     : https://prove2.me/theorems/ffe4239c-0821-4966-a6d3-483aafbb82ab
-- title:
--   Phi CMin: bs apply
-- statement:
--   The Phi CMin construction uses the bs apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinR.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinR.lean#L16-L17

import Definitions.hex_44.hex_f6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinB
import Definitions.hex_98.hex_d5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinR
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin
open NumberField Module Formalism.MainNotions.ModuliIntegralCharts ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.bs_apply (b : Basis ι ℤ Y) (a : ι) (y : Y) : bs b a y = (b.repr y a : ℝ) := by sorry
