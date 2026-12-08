-- Prove2me | Theorems.hex_ec.hex_04.Thm_Prove2MeSteinerbergerDelayPeriods_resonant_obstruction
-- name    : Prove2MeSteinerbergerDelayPeriods.resonant_obstruction
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:48:57.156644+00:00
-- url     : https://prove2.me/theorems/ec044918-8ef4-56c7-a264-98dd771dd512
-- title:
--   A resonant-period solution with a negative point is constant
-- statement:
--   If T>0 divides one as a real period, every continuously differentiable T-periodic solution of the one-sided equation with a negative value is constant. [Original source](https://www.impan.pl/shop/en/publication/transaction/download/product/91307#page=13) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-one-sided-delay-rigidity/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-one-sided-delay-rigidity/AUDIT.md)
-- source:
--   Stefan Steinerberger, A rigidity phenomenon for the Hardy–Littlewood maximal function, §3.1, https://www.impan.pl/shop/en/publication/transaction/download/product/91307#page=13

import Definitions.hex_fb.hex_b5.Def_Prove2MeSteinerbergerDelayPeriods

open Prove2MeSteinerbergerDelayPeriods

open scoped BigOperators

theorem Prove2MeSteinerbergerDelayPeriods.resonant_obstruction (T : ℝ) (hT : 0 < T) (hR : Resonant T) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f T) (hE : OneSided f)
    (hn : ∃ x, f x < 0) : ∃ c : ℝ, ∀ x, f x=c := by sorry
