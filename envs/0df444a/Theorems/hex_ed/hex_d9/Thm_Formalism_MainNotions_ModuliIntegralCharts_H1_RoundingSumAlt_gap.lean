-- Prove2me | Theorems.hex_ed.hex_d9.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_RoundingSumAlt_gap
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt.gap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:07:30.636751+00:00
-- url     : https://prove2.me/theorems/edd9ea27-b63a-4122-9851-28d9255c9bdd
-- title:
--   Rounding Sum Alt: gap
-- statement:
--   The Rounding Sum Alt construction uses the gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/RoundingSum.lean#L50-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/RoundingSum.lean#L50-L69

import Definitions.hex_4d.hex_61.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FramedFamilyStatement
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_de.hex_77.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RoundingSum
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {D : DegData V (maximalIdeal V)} {Q : D.toPre.X → ℤ}

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt.gap (hϖ : Irreducible ϖ) (hQ : IsQ D.toPre ϖ Q) (χ' : D.toPre.X) (f : D.toPre.X →+ D.toPre.X)
    (hmin : ∀ z, Q χ' ≤ Q (χ' + f z)) (hf : ∀ z, z ≠ 0 → f z ≠ 0) (k : ℕ) (hk : 2 ≤ k)
    (z : D.toPre.X) (hz : z ≠ 0) : Q χ' < Q (χ' + k • f z) := by sorry
