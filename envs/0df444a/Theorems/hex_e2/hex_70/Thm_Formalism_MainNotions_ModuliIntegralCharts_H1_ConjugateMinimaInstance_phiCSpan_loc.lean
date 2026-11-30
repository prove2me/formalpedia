-- Prove2me | Theorems.hex_e2.hex_70.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ConjugateMinimaInstance_phiCSpan_loc
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance.phiCSpan_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:04:27.403108+00:00
-- url     : https://prove2.me/theorems/e2701d77-27d3-57fb-974f-df14fd61d38a
-- title:
--   Conjugate Minima Instance: phi CSpan loc
-- statement:
--   The Conjugate Minima Instance construction uses the phi CSpan loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ConjugateMinimaInstance.lean#L85-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ConjugateMinimaInstance.lean#L85-L96

import Definitions.hex_f3.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSpan
import Definitions.hex_80.hex_58.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinima
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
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
open Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance
open NumberField Formalism.MainNotions.ModuliIntegralCharts Formalism.BasicNotions

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance.phiCSpan_loc (D : D7) : ∃ w₀ : 𝓞 D.host.E, (w₀ : D.host.E) + D.host.conj w₀ = 1 ∧
    ∀ {r j p : ℕ} (L : Loc D r j p) {Z : L.Mdl} (y : L.Pt Z) (k : ℕ) (x : Fin k → L.Ylat y),
      (∀ u : L.Ylat y, ∃ n : ℕ, 0 < n ∧ n • u ∈ Submodule.span (𝓞 D.host.E) (Set.range x)) →
      L.phiCy y ≤ ∑ b, L.be y (w₀ • x b) (x b) := by sorry
