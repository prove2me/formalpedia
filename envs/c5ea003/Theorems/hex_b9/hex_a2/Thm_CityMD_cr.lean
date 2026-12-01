-- Prove2me | Theorems.hex_b9.hex_a2.Thm_CityMD_cr
-- name    : CityMD.cr
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T23:49:54.097168+00:00
-- url     : https://prove2.me/theorems/b9a2e6f4-cbc7-5aaa-b67e-01c310130183
-- title:
--   Merkle–Damgård with suffix-free padding is collision resistant
-- statement:
--   For a suffix-free padding there is a fixed black-box reduction, making at most $|\mathrm{pad}\,m|+|\mathrm{pad}\,m'|$ compression calls, such that for every keyed compression family $f$ and collision finder $A$: $\mathrm{Adv}^{\mathrm{cr}}_{\mathrm{mdHash}}(A) \le \mathrm{Adv}^{\mathrm{cr}}_f(E\circ A)$.

import Mathlib
import Definitions.hex_b2.hex_cf.Def_CityMD

open Cryptography.MerkleDamgard CityMD

/-- Merkle–Damgård with a suffix-free padding is collision resistant: a fixed
black-box reduction, making at most `|pad m| + |pad m'|` compression calls,
turns any collision finder for the hash into one for the compression family
with at least the same advantage. -/
theorem CityMD.cr {K S B M : Type} [Fintype K] [DecidableEq S] [DecidableEq B]
    [Inhabited S] [Inhabited B] (pad : M → List B) (hpad : SuffixFree pad) (iv : S) :
    ∃ E : List B → List B → OComp (S × B) S ((S × B) × (S × B)),
      ∀ (f : K → S → B → S) (A : K → M × M),
        (∀ k, (E (pad (A k).1) (pad (A k).2)).queries (uncurried (f k)) ≤
          (pad (A k).1).length + (pad (A k).2).length) ∧
        advCR (fun k => mdHash (f k) iv pad) A ≤
          advCR (fun k => uncurried (f k))
            (fun k => (E (pad (A k).1) (pad (A k).2)).run (uncurried (f k))) := by sorry
