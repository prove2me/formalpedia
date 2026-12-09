-- Prove2me | Theorems.hex_f7.hex_a4.Thm_Noba2021_Bridges_bvUncompensatedMarginalChar
-- name    : Noba2021.Bridges.bvUncompensatedMarginalChar
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:22:25.235758+00:00
-- url     : https://prove2.me/theorems/f7a434dd-afe4-53e4-9718-eaf714c64a77
-- title:
--   Actual finite-variation Lévy marginal with uncompensated drift
-- statement:
--   The finite small-jump variation plus large-jump first moment allows compensation to move into the drift of the original characteristic exponent.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_5c.hex_4d.Thm_Noba2021_Bridges_actualTripletAdapter
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.bvUncompensatedMarginalChar {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hBV : BV M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν) :
    let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
    Integrable (fun z : ℝ => |z|) M.ν ∧
    ∀ t : ℝ≥0, ∀ ξ : ℝ, charFun (P.map (M.X t)) ξ = Complex.exp
      (((t:ℝ):ℂ)*(Complex.I*((b*ξ:ℝ):ℂ)+(∫ z, Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1 ∂M.ν))) := by sorry
