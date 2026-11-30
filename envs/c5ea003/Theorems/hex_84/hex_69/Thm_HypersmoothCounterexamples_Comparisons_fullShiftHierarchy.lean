-- Prove2me | Theorems.hex_84.hex_69.Thm_HypersmoothCounterexamples_Comparisons_fullShiftHierarchy
-- name    : HypersmoothCounterexamples.Comparisons.fullShiftHierarchy
-- status  : Proved
-- author  : @username
-- created : 2026-11-27T15:04:25.288459+00:00
-- url     : https://prove2.me/theorems/84698f3b-134a-476b-b79c-be67579cf8da
-- title:
--   Theorem 1.3 — The hierarchy of binary, countable and Cantor shifts
-- statement:
--   Write $B_d$, $I_d$, and $C_d$ for the full common-future shifts in dimension $d$ over the binary, countably infinite, and Cantor alphabets. Here $E_1$ is eventual equality of sequences of Cantor reals.
--
--   For every $d\ge2$,
--
--   $$
--                 B_d<_B I_d<_B C_d\le_B B_{d+1}.
--   $$
--
--   In particular the binary shifts in successive dimensions have distinct
--   degrees, and $I_d<_B B_{d+1}$. Moreover, every Borel homomorphism from
--   $C_d$ to $I_d$ sends a continuously embedded copy of $E_1$ to arrays
--   which all agree on one common translated orthant.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Theorem 1.3 (main:hierarchy), TeX line 53

import Definitions.hex_0c.hex_ae.Def_QuadrantBenchmarks20261127
set_option autoImplicit false
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

theorem HypersmoothCounterexamples.Comparisons.fullShiftHierarchy
    (d : ℕ) (hd : 2 ≤ d) :
    BorelStrict (ShiftRel d Bool) (ShiftRel d ℕ) ∧
    BorelStrict (ShiftRel d ℕ) (ShiftRel d Cantor) ∧
    BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) Bool) ∧
    BorelStrict (ShiftRel d Bool) (ShiftRel (d + 1) Bool) ∧
    BorelStrict (ShiftRel d ℕ) (ShiftRel (d + 1) Bool) ∧
    (∀ f : (Quadrant d → Cantor) → (Quadrant d → ℕ),
      Measurable f →
      (∀ x y, ShiftRel d Cantor x y → ShiftRel d ℕ (f x) (f y)) →
      ∃ (η : (ℕ → Cantor) → (Quadrant d → Cantor)) (a : Quadrant d),
        Topology.IsEmbedding η ∧ (∀ r s, E1 r s ↔ ShiftRel d Cantor (η r) (η s)) ∧
          ∀ r s, forward a (f (η r)) = forward a (f (η s))) := by sorry
