-- Prove2me | Theorems.hex_e1.hex_85.Thm_P07EffectiveEightQuarticExactRankSpectrum
-- name    : P07EffectiveEightQuarticExactRankSpectrum
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T19:32:47.8581+00:00
-- url     : https://prove2.me/theorems/e185f059-02b8-5017-91a7-71e9c063d8e8
-- title:
--   Exact multiplication rank spectrum for effective eight-variable square-zero quartics
-- statement:
--   Let $A=\mathbb F_2[x_0,\ldots,x_7]/(x_0^2,\ldots,x_7^2)$. Among homogeneous quartics whose complementary four-form has contraction rank $8$, the possible ranks of multiplication on $A$ are exactly $30,32,34,36,38,40,42,44,46$. The statement proves both exclusion of all other ranks and attainment of each listed rank. It concerns this finite algebraic model, not an Extended Frege lower bound.
-- source:
--   Original P07 event: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl; previously proved rank exclusion: https://prove2.me/theorems/ad9b298d-b0e3-5f9b-9602-ac8a53a7d600; minimum rank: https://prove2.me/theorems/242e9a10-f976-51ca-ab17-21daf5d6326a

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
import Definitions.hex_53.hex_ba.Def_P07QuarticMultiplication

theorem P07EffectiveEightQuarticExactRankSpectrum (r : ℕ) :
    (∃ f : Finset (Fin 8) → ZMod 2,
      Module.finrank (ZMod 2)
        (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8 ∧
      (P07GlobalUpper.multiplication f).rank = r) ↔
    r = 30 ∨ r = 32 ∨ r = 34 ∨ r = 36 ∨ r = 38 ∨
      r = 40 ∨ r = 42 ∨ r = 44 ∨ r = 46 := by sorry
