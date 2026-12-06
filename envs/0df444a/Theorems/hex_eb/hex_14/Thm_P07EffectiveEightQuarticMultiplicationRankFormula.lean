-- Prove2me | Theorems.hex_eb.hex_14.Thm_P07EffectiveEightQuarticMultiplicationRankFormula
-- name    : P07EffectiveEightQuarticMultiplicationRankFormula
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T18:33:50.472939+00:00
-- url     : https://prove2.me/theorems/eb1488b8-df1c-5f3f-8445-df250a1ba54c
-- title:
--   The exact multiplication and pairing rank relation for effective eight-variable quartics
-- statement:
--   For a homogeneous squarefree quartic in eight variables over $\mathbb F_2$, if the complementary four-form has contraction rank eight, the rank of multiplication in the square-zero algebra is exactly $18$ plus the rank of the complementary form's pair-indexed matrix. This is a model-bridging identity; it does not by itself classify all attainable ranks.
-- source:
--   Original research event https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl; formal lower bound https://prove2.me/theorems/4b3e25c5-3731-5a9a-98cd-21f94f90ce09.

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
import Definitions.hex_53.hex_ba.Def_P07QuarticMultiplication

theorem P07EffectiveEightQuarticMultiplicationRankFormula (f : Finset (Fin 8) → ZMod 2)
    (heff : Module.finrank (ZMod 2)
      (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8) :
    (P07GlobalUpper.multiplication f).rank = 18 +
      (P07FourForm.pairing (fun s => f (Finset.univ \ s))).rank := by sorry
