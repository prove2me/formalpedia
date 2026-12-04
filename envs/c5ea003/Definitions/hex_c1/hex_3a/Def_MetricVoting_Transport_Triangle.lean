-- Prove2me | Definitions.hex_c1.hex_3a.Def_MetricVoting_Transport_Triangle
-- name    : MetricVoting_Transport_Triangle
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:49:12.064574+00:00
-- url     : https://prove2.me/theorems/c13a59de-9dae-58a4-9a8f-45b1cbe4f2ca
-- title:
--   Triangle inequality for finite earth mover distance

import Definitions.hex_dc.hex_e9.Def_MetricVoting_Transport_Gluing

/-!
# Triangle inequality for finite earth mover distance
-/

set_option autoImplicit false

namespace MetricVoting.Transport

open scoped BigOperators ENNReal Classical

noncomputable section

variable {A : Type*} [Fintype A] [PseudoMetricSpace A]

/-- Finite earth mover distance satisfies the triangle inequality. -/
theorem emd_triangle (p q r : PMF A) :
    emd p r ≤ emd p q + emd q r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨x₁, hx₁, hx₁lt⟩ :=
    Real.lt_sInf_add_pos (feasibleCosts_nonempty p q) hhalf
  obtain ⟨c₁, rfl⟩ := hx₁
  change transportCost dist c₁ < emd p q + ε / 2 at hx₁lt
  obtain ⟨x₂, hx₂, hx₂lt⟩ :=
    Real.lt_sInf_add_pos (feasibleCosts_nonempty q r) hhalf
  obtain ⟨c₂, rfl⟩ := hx₂
  change transportCost dist c₂ < emd q r + ε / 2 at hx₂lt
  calc
    emd p r ≤ transportCost dist (Coupling.glue c₁ c₂) :=
      emd_le_transportCost p r _
    _ ≤ transportCost dist c₁ + transportCost dist c₂ :=
      transportCost_glue_le c₁ c₂
    _ ≤ emd p q + emd q r + ε := by linarith

end

end MetricVoting.Transport


