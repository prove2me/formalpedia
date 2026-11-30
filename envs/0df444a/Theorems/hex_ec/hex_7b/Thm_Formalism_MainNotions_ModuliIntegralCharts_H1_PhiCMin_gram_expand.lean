-- Prove2me | Theorems.hex_ec.hex_7b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_gram_expand
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.gram_expand
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:14:07.690044+00:00
-- url     : https://prove2.me/theorems/ec7b7468-7462-5e2b-a218-a3774eae892b
-- title:
--   Phi CMin: gram expand
-- statement:
--   The Phi CMin construction uses the gram expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinR.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinR.lean#L19-L26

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

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.gram_expand (b : Basis ι ℤ Y) (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) (v w : Y) :
    ∑ a, ∑ c, β (b a) (b c) * (bs b a v * bs b c w) = β v w := by sorry
