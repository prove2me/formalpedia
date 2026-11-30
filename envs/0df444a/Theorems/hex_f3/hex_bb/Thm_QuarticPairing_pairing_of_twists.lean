-- Prove2me | Theorems.hex_f3.hex_bb.Thm_QuarticPairing_pairing_of_twists
-- name    : QuarticPairing.pairing_of_twists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T19:38:20.018921+00:00
-- url     : https://prove2.me/theorems/f3bb3a5c-a893-5405-ae14-cfeadcc2b379
-- title:
--   Quartic Pairing: pairing of twists
-- statement:
--   **The pairing of the twists.** If `g̃(c)² = -κ c/|c|` (or `g̃(c) = 0`) on the support of `Λ`,
--   with `κ` a fixed unit, then `S_β(X; 1) = -κ conj S_β(X; 0)` for every `X`.
--
--   Source: https://github.com/jkfarland-bot/QuarticPairing/blob/7ad815405be5e161e2c48dd9d4413ae5a214b9b8/Solution.lean#L30-L33
-- source:
--   https://github.com/jkfarland-bot/QuarticPairing/blob/7ad815405be5e161e2c48dd9d4413ae5a214b9b8/Solution.lean#L30-L33

module
public import Definitions.hex_62.hex_58.Def_QuarticPairing
public import Definitions.hex_c6.hex_34.Def_QuarticPairing_Solution
set_option autoImplicit true
@[expose] public section
public section
open Complex Finset Asymptotics
noncomputable section
open QuarticPairing

theorem QuarticPairing.pairing_of_twists (g : GaussianInt → ℂ) (Λ : GaussianInt → ℝ) (β : GaussianInt) {κ : ℂ}
    (hκ : ‖κ‖ = 1) (h12 : ∀ c, Λ c ≠ 0 → g c = 0 ∨ g c ^ 2 = -κ * unitDir c) (X : ℕ) :
    twistedSum g Λ β X 1 = -κ * starRingEnd ℂ (twistedSum g Λ β X 0) := by sorry
