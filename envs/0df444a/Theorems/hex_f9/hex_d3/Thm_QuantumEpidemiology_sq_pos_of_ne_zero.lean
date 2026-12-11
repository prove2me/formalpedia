-- Prove2me | Theorems.hex_f9.hex_d3.Thm_QuantumEpidemiology_sq_pos_of_ne_zero
-- name    : QuantumEpidemiology.sq_pos_of_ne_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:17:33.536582+00:00
-- url     : https://prove2.me/theorems/f9d33413-0df3-5105-b10a-d079eda79225
-- title:
--   Sq pos of ne zero (ARR-2026-00J5KCDCPB8E9BAN)
-- statement:
--   Formalized theorem `QuantumEpidemiology.sq_pos_of_ne_zero` from **Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-Wave Rabi Epidemics** (`ARR-2026-00J5KCDCPB8E9BAN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L26-L40

theorem QuantumEpidemiology.sq_pos_of_ne_zero (x : Int) (hx : x ≠ 0) : 0 < x * x := by sorry
