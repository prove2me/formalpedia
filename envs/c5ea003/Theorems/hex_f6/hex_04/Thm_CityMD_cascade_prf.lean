-- Prove2me | Theorems.hex_f6.hex_04.Thm_CityMD_cascade_prf
-- name    : CityMD.cascade_prf
-- status  : Open
-- author  : @axhoover
-- created : 2026-11-30T23:51:02.363892+00:00
-- url     : https://prove2.me/theorems/f604b736-50dc-573c-970b-f553c2fdab2e
-- title:
--   The cascade is a PRF on prefix-free inputs
-- statement:
--   For a nonempty finite key set, every prefix-free distinguisher making at most $q$ queries of at most $\ell$ blocks against the cascade of $f$ yields a $q$-query distinguisher $D$ against $f$ with $\mathrm{Adv}^{\mathrm{prf}}_{\mathrm{cascade}_f}(A) \le q\,\ell\,\mathrm{Adv}^{\mathrm{prf}}_f(D)$ (Bellare–Canetti–Krawczyk 1996).

import Mathlib
import Definitions.hex_b2.hex_cf.Def_CityMD

open Cryptography.MerkleDamgard CityMD

/-- The cascade is a PRF on prefix-free queries (Bellare–Canetti–Krawczyk 1996):
a prefix-free distinguisher making at most `q` queries of at most `ℓ` blocks has
advantage at most `q ℓ` times that of some `q`-query distinguisher against `f`. -/
theorem CityMD.cascade_prf {K B : Type} [Fintype K] [Nonempty K] [DecidableEq K] [Fintype B]
    [DecidableEq B] (ℓ q : ℕ) (f : K → B → K) (A : OComp (Msg B ℓ) K Bool)
    (hq : ∀ O, A.queries O ≤ q) (hA : PrefixFree A) :
    ∃ D : OComp B K Bool, (∀ O, D.queries O ≤ q) ∧
      advPRF (fun k (x : Msg B ℓ) => cascade f k x) A ≤ q * ℓ * advPRF f D := by sorry
