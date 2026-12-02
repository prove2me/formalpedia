-- Prove2me | Theorems.hex_ea.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_gaugeExp_add_tb
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ZM.gaugeExp_add_tb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:59:06.09115+00:00
-- url     : https://prove2.me/theorems/eab99ede-4d27-5fbe-bdfa-2e138c8c454a
-- title:
--   ZM: gauge Exp add tb
-- statement:
--   The ZM construction uses the gauge Exp add tb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ZeroModeAddLattice.lean#L78-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ZeroModeAddLattice.lean#L78-L120

import Definitions.hex_c7.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealSpan
import Definitions.hex_66.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddLattice
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}

theorem ReciprocityTheory.ChartRestriction.G.I2.ZM.gaugeExp_add_tb (hI : IsSplit P I) (γ v : Vsp X.dim) (t : Fin (Module.finrank ℝ (IR I)) → ℝ) :
    gaugeExp I γ (v + tb hI t) = gaugeExp I γ v -
      2 * Real.pi * Complex.I * ∑ i, ((Hf γ ((Ib hI i : IR I) : Vsp X.dim)).im : ℂ) * (t i : ℂ) := by sorry
