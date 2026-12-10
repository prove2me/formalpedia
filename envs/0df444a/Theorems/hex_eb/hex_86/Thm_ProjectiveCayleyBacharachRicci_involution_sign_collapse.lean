-- Prove2me | Theorems.hex_eb.hex_86.Thm_ProjectiveCayleyBacharachRicci_involution_sign_collapse
-- name    : ProjectiveCayleyBacharachRicci.involution_sign_collapse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T08:01:02.099453+00:00
-- url     : https://prove2.me/theorems/eb862c43-3714-5171-a3b5-899bf363bccc
-- title:
--   Involution sign collapse: Theorem 9 (Exact Coordinate Collapse Under Sign-Flip Reproduction):
-- statement:
--   Theorem 9 (Exact Coordinate Collapse Under Sign-Flip Reproduction):
--       In the simultaneous eigenbasis of commuting involutions `D_i = diag(eps_{i,a})`
--       (`eps in {-1, +1}`), the reproduction identity `eps_i * eps_j * (y_i - y_j) = -(y_i - y_j)`
--       forces `y_i = y_j` whenever `eps_i = eps_j`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProjectiveCayleyBacharachRicci.involution_sign_collapse` from `lean/ProjectiveCayleyBacharachRicci.lean` (`ARR-2026-0DH9B5MBAB8R5AY7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups", AIRR.SCIENCE record ARR-2026-0DH9B5MBAB8R5AY7, https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/ — lean/ProjectiveCayleyBacharachRicci.lean#L164-L173

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem ProjectiveCayleyBacharachRicci.involution_sign_collapse (ei ej yi yj : Int)
    (hei : ei = 1 ∨ ei = -1) (hej : ej = 1 ∨ ej = -1)
    (hrep : ei * ej * (yi - yj) = -(yi - yj)) (heq : ei = ej) :
    yi = yj := by sorry
