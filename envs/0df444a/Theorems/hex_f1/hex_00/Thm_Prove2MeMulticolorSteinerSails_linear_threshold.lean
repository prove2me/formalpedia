-- Prove2me | Theorems.hex_f1.hex_00.Thm_Prove2MeMulticolorSteinerSails_linear_threshold
-- name    : Prove2MeMulticolorSteinerSails.linear_threshold
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:45.193486+00:00
-- url     : https://prove2.me/theorems/f100d5fc-b26f-50da-832a-d5ddb4ef0bb6
-- title:
--   Polynomial independence-number bound for every sail-free colored linear triple system
-- statement:
--   For every fixed t≥1 there exists C>0 so that if a linear triple system on n vertices has independence number at most a and a t-coloring with no monochromatic sail, then n≤C·a^(2−2^(−t)). [Original source](https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/multicolor-steiner-sail/random-systems.md)
-- source:
--   Granath–Gyárfás–Hardee–Watson–Wu, multicolor sail question, https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf

import Definitions.hex_f2.hex_d2.Def_Prove2MeMulticolorSteinerSails

open Prove2MeMulticolorSteinerSails

open scoped BigOperators

theorem Prove2MeMulticolorSteinerSails.linear_threshold (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n a : ℕ, ∀ F : System n, Linear F →
      (∀ S : Finset (Fin n), (∀ B ∈ F, ¬ B ⊆ S) → S.card ≤ a) →
      ∀ color : Block F → Fin t, sailCount color Finset.univ=0 →
        (n : ℝ) ≤ C*(a : ℝ)^(2-((2 : ℝ)^t)⁻¹) := by sorry
