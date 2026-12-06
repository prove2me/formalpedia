-- Prove2me | Theorems.hex_e7.hex_06.Thm_P07FinsetEffectiveEightRankForty
-- name    : P07FinsetEffectiveEightRankForty
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T19:27:36.038897+00:00
-- url     : https://prove2.me/theorems/e7065fd7-413a-553b-8f15-b72f8f97bccc
-- title:
--   An effective eight-variable quartic of multiplication rank 40 in the finite-set model
-- statement:
--   There exists a homogeneous squarefree quartic in the eight-variable square-zero algebra over $\mathbb F_2$ whose complementary four-form has contraction rank $8$ and whose multiplication map has rank $40$. This states attainability in the same finite-set model used for the general rank bound and formula.
-- source:
--   Explicit effective-eight rank-40 witness, P07 research event P07:v3:20261205T101030Z:01: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl; multiplication-rank formula https://prove2.me/theorems/eb1488b8-df1c-5f3f-8445-df250a1ba54c

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
import Definitions.hex_53.hex_ba.Def_P07QuarticMultiplication

theorem P07FinsetEffectiveEightRankForty : ∃ f : Finset (Fin 8) → ZMod 2,
    Module.finrank (ZMod 2)
      (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8 ∧
    (P07GlobalUpper.multiplication f).rank = 40 := by sorry
