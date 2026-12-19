-- Prove2me | Theorems.hex_dd.hex_f3.Thm_CPT2_core_pt
-- name    : CPT2.core_pt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:07:45.29673+00:00
-- url     : https://prove2.me/theorems/ddf39e3f-e91a-59e4-897a-2ce2469ae184
-- title:
--   Carbon pricing: the minimal-price algorithm runs in polynomial time
-- statement:
--   The algorithm `core` of the definition file `CPT2_Core` runs in polynomial time. Its input is an instance record $(n_V,E,\mathcal C,B)$ in a binary encoding, and its output is a rational number in the standard encoding.
--
--   The algorithm has four stages: it computes the constants, runs the rounded central-cut ellipsoid method on the Lagrangian dual, rounds the recovered loads to denominators at most $\Delta$, and solves an exact LP for the minimal price. Each stage, and their composition, is computable in time polynomial in the input length.
--
--   This is the complexity half of Theorem 5.2.
--
--   **Formalization Note** Polynomial time is the Complexitylib notion `ComputableInPolyTime` for multi-tape Turing machines, with input encoding `encInpB` and output encoding `Encoding.encRat`.
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5, Theorem 5.2 (p. 32); running-time analysis

import Definitions.hex_83.hex_3c.Def_CPT2_Core

open Turing.MultiTapeTM

theorem CPT2.core_pt : ComputableInPolyTime CPT2.core CPT2.encInpB Encoding.encRat := by sorry
