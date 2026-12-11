-- Prove2me | Theorems.hex_df.hex_00.Thm_QuantumCRNT_T06_block0_unique_equilibrium
-- name    : QuantumCRNT.T06_block0_unique_equilibrium
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:31:11.539159+00:00
-- url     : https://prove2.me/theorems/df00e665-0cc2-5020-b097-9113e5e9cda8
-- title:
--   T06 block0 unique equilibrium: T06: Unique steady-state balance of Block 0 for every g > 0:
-- statement:
--   T06: Unique steady-state balance of Block 0 for every g > 0:
--       [-kp, km, 0, 0] . [km, kp, kp, kp] = 0 and all three dark/bright rows vanish.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCRNT.T06_block0_unique_equilibrium` from `lean/QuantumCRNT.lean` (`ARR-2026-0F7TWRXXRA9NNBTB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Chemical Reaction Network Theory: Commutant-Deficiency Breakdown of Feinberg-Horn-Jackson Uniqueness, Chiral Quantum Chemical Clocks, All-L Quadratic Mi", AIRR.SCIENCE record ARR-2026-0F7TWRXXRA9NNBTB, https://airr.science/papers/ARR-2026-0F7TWRXXRA9NNBTB/ — lean/QuantumCRNT.lean#L103-L120

theorem QuantumCRNT.T06_block0_unique_equilibrium (kp km g : Int) :
    (-kp) * km + km * kp = 0 ∧
    3 * (kp * km) + (-2 * g - 3 * km) * kp + g * kp + g * kp = 0 ∧
    g * kp + (-2 * g) * kp + g * kp = 0 := by sorry
