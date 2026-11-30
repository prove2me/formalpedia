-- Prove2me | Theorems.hex_49.hex_ab.Thm_ReorderL7_wheel_speedup_le
-- name    : ReorderL7.wheel_speedup_le
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T16:28:14.56525+00:00
-- url     : https://prove2.me/theorems/49abfbdc-a5ea-4811-9507-721a1df5b6de
-- title:
--   The protocol-A T1 wheel law, derived.
-- statement:
--   **The protocol-A T1 wheel law, derived.**  A policy behind a mod-`M` wheel
--   still has to touch `φ(M)·m` of the `M·m` candidates, so by the touch floor its
--   speedup against the full scan is at most `M/φ(M)`.
--
--   ```lean
--   theorem ReorderL7.wheel_speedup_le{M m : ℕ} (hM : 0 < M) (hphi : 0 < Nat.totient M) :
--       ((((M * m : ℕ) : ℝ) + 1) / 2) / (((((Nat.totient M * m : ℕ) : ℝ)) + 1) / 2)
--         ≤ (M : ℝ) / (Nat.totient M : ℝ) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/ReorderWindowFamilyKeepFraction.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/ReorderWindowFamilyKeepFraction.lean#L193

-- Thm stub generated from Novelty/ReorderWindowFamilyKeepFraction.lean
import Mathlib
import Definitions.hex_e7.hex_1c.Def_Novelty_ReorderExtremalitySignFlip
import Definitions.hex_aa.hex_fa.Def_Novelty_ReorderFrontLoadingCertification
import Definitions.hex_39.hex_bd.Def_Novelty_ReorderWindowFamilyKeepFraction
/-
# The sign flip is universal across window families, and the wheel law is a theorem

Fourth instalment of the GAP-L7' programme.  Two closures:

## A.  Window-ratio family : the sign flip is not an artefact of `q < 2p`

A generator that advertises `q < k·p` licenses the balance window
`[√N/√k, √N]`.  Repeating the round-76 analysis for a general window ratio gives
a closed-form crossover

`δ*(k) = 8√k(√k - 1)/(√k + 1)²`

(`signflip_window_family`), specialising to `80 - 56√2` at `k = 2`
(`crossoverWidthK_two`).  The decisive structural fact is

`crossoverWidthK_lt_band : 1 < k → δ*(k) < k - 1`,

i.e. **the crossover always lies strictly inside the admissible band range**.
So for *every* advertised balance ratio there are two admissible populations on
which the same two committed policies swap winners
(`signflip_universal`): the falsification of GAP-L7-as-drafted is not a corner
of the `q < 2p` convention, it is a property of the whole REORDER family.

## B.  L7-d : the structural keep fraction, extracted rather than booked

`card_coprime_block` counts the survivors of a mod-`M` wheel exactly:
`φ(M)·m` out of `M·m`.  Since a reordering is a bijection it cannot change that
count (`touched_card_reorder_invariant`), so `μ_eff = φ(M)/M` is a *conserved
quantity of the transcript*, not an experimenter's booking.  Feeding it into the
touch floor gives the protocol-A T1 law as a theorem:

`wheel_speedup_le : S ≤ M/φ(M)`,  and at `M = 30`,  `S ≤ 15/4 = 3.75`
(`wheel_thirty_law`) — the value the wheel arm measured as 3.7331–3.7496.

-- !-- Lab Notes -- !--
-- Monte-Carlo (n = 1500 per band, seed 20260831, genuine 24-bit semiprimes)
-- brackets the k = 2 crossover between delta = 0.80 (ascending still wins,
-- desc/asc = 1.0200) and delta = 0.75 (descending wins, desc/asc = 0.9273),
-- against the closed form 80 - 56*sqrt 2 = 0.804041 proved here.
-- Measured wheel speedups 3.7331 / 3.741 / 3.7496 sit under the derived
-- 15/4 = 3.75 ceiling, gaps 0.45% / 0.24% / 0.01%.
-/

open ReorderL7

open Finset

noncomputable section

/-! ## A.  The window-ratio family -/







/-! ## B.  The structural keep fraction of a wheel -/

theorem ReorderL7.wheel_speedup_le{M m : ℕ} (hM : 0 < M) (hphi : 0 < Nat.totient M) :
    ((((M * m : ℕ) : ℝ) + 1) / 2) / (((((Nat.totient M * m : ℕ) : ℝ)) + 1) / 2)
      ≤ (M : ℝ) / (Nat.totient M : ℝ) := by sorry
