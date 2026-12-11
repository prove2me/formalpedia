-- Prove2me | Theorems.hex_fe.hex_60.Thm_QuantumCRNT_T30_ring_L4_exact_gap_at_g_eq_3w
-- name    : QuantumCRNT.T30_ring_L4_exact_gap_at_g_eq_3w
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:32:54.656063+00:00
-- url     : https://prove2.me/theorems/fe6044cb-c89a-5159-b331-d391cc09db9f
-- title:
--   T30 ring L4 exact gap at g eq 3w: T30: Exact L=4 Ring C_4 sector m=1 & m=2 crossing at g = 3*s (where s = sqrt(2)*Om, 16*Om^2 = 8*s^2):
-- statement:
--   T30: Exact L=4 Ring C_4 sector m=1 & m=2 crossing at g = 3*s (where s = sqrt(2)*Om, 16*Om^2 = 8*s^2):
--       In m=1, lam^2 + 3*s*lam + 2*s^2 = (lam + s)*(lam + 2*s) vanishes at lam = -s!
--       In m=2, lam^3 + 6*s*lam^2 + 17*s^2*lam + 12*s^3 ALSO vanishes at lam = -s!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCRNT.T30_ring_L4_exact_gap_at_g_eq_3w` from `lean/QuantumCRNT.lean` (`ARR-2026-0F7TWRXXRA9NNBTB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Chemical Reaction Network Theory: Commutant-Deficiency Breakdown of Feinberg-Horn-Jackson Uniqueness, Chiral Quantum Chemical Clocks, All-L Quadratic Mi", AIRR.SCIENCE record ARR-2026-0F7TWRXXRA9NNBTB, https://airr.science/papers/ARR-2026-0F7TWRXXRA9NNBTB/ — lean/QuantumCRNT.lean#L400-L415

theorem QuantumCRNT.T30_ring_L4_exact_gap_at_g_eq_3w (s : Int) :
    (-s) * (-s) + 3 * s * (-s) + 2 * (s * s) = 0 ∧
    (-s) * (-s) * (-s) + 6 * s * ((-s) * (-s)) + 17 * (s * s) * (-s) + 12 * (s * s * s) = 0 := by sorry
