-- Prove2me | Theorems.hex_ef.hex_53.Thm_NRR_EMP_VariableBody_tendsto_cell_indicator_ae
-- name    : NRR.EMP.VariableBody.tendsto_cell_indicator_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:31:31.995415+00:00
-- url     : https://prove2.me/theorems/ef53e0c0-5574-51ff-8aa9-54fc7c7865e5
-- title:
--   Variable Body: tendsto cell indicator ae
-- statement:
--   **Almost-everywhere stability of the cell indicator.** As the body, sites, and weights tend to a
--   limit along an arbitrary filter, the `0/1` indicator of the restricted power cell of site `i`
--   converges pointwise almost everywhere to the indicator of the limiting cell.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/IndicatorStability.lean#L120-L178
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/IndicatorStability.lean#L120-L178

import Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_30.hex_7e.Def_NRR_EMP_VariableBody_IndicatorStability
set_option autoImplicit true
open MeasureTheory Filter Topology
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ} (hA : 0 < A)

theorem NRR.EMP.VariableBody.tendsto_cell_indicator_ae
    {α : Type*} {l : Filter α}
    {C : α → BodySpace K A} {C₀ : BodySpace K A}
    {s : α → Config n} {s₀ : Config n}
    {w : α → Fin n → ℝ} {w₀ : Fin n → ℝ}
    (hC : Tendsto C l (𝓝 C₀))
    (hs : Tendsto s l (𝓝 s₀))
    (hw : Tendsto w l (𝓝 w₀))
    (i : Fin n) :
    ∀ᵐ x ∂volume,
      Tendsto
        (fun a =>
          (cellSet hA (C a) (s a) (w a) i).indicator
            (fun _ => (1 : ℝ)) x)
        l
        (𝓝
          ((cellSet hA C₀ s₀ w₀ i).indicator
            (fun _ => (1 : ℝ)) x)) := by sorry
