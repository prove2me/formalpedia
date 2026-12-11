-- Prove2me | Theorems.hex_f8.hex_04.Thm_QuantumIonChannels_T26_optimal_dephasing_subthreshold_current
-- name    : QuantumIonChannels.T26_optimal_dephasing_subthreshold_current
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:12:33.878356+00:00
-- url     : https://prove2.me/theorems/f8043fff-93e1-5220-8979-d2b024324d1d
-- title:
--   T26 optimal dephasing subthreshold current: T26: Optimal dephasing A_* = |V| maximizing subthreshold inward current I_inw(V; A):
-- statement:
--   T26: Optimal dephasing A_* = |V| maximizing subthreshold inward current I_inw(V; A):
--       Vabs*(A^2 + A*y + Vabs^2) - A*(2*Vabs^2 + Vabs*y) = Vabs*(A - Vabs)^2 >= 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumIonChannels.T26_optimal_dephasing_subthreshold_current` from `lean/QuantumIonChannels.lean` (`ARR-2026-0XZ2Q78ANE90T85B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Neural Ion-Channel Gating and Excitability: Viète-Trisection Firing Thresholds, Dephasing-Triggered Action Potentials, and Global Bendix", AIRR.SCIENCE record ARR-2026-0XZ2Q78ANE90T85B, https://airr.science/papers/ARR-2026-0XZ2Q78ANE90T85B/ — lean/QuantumIonChannels.lean#L365-L376

theorem QuantumIonChannels.T26_optimal_dephasing_subthreshold_current (A y Vabs : Int) :
    Vabs * (A * A + A * y + Vabs * Vabs) - A * (2 * (Vabs * Vabs) + Vabs * y)
    = Vabs * ((A - Vabs) * (A - Vabs)) := by sorry
