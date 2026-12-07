-- Prove2me | Theorems.hex_fa.hex_82.Thm_CityROM_merkle_secure
-- name    : CityROM.merkle_secure
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:52.848252+00:00
-- url     : https://prove2.me/theorems/fa820fa9-f462-52b6-952f-ff023b3329ae
-- title:
--   Merkle puzzles: an eavesdropper needs order $n^2$ queries
-- statement:
--   In the Merkle puzzle protocol over a uniformly random $H:D\to R$ (Alice sends $a=(H(x_i))_{i\le n}$, Bob sends the index $i$ of his first match, or $\bot$), let $E$ be an eavesdropper that sees the transcript $(a,i)$, makes at most $q<|D|$ queries to $H$, and outputs a guess. Then
--   $$\Pr\bigl[i\neq\bot\ \wedge\ E^H(a,i)=x_i\bigr]\le\frac{q+1}{|D|-q},$$
--   independently of $n$ and $|R|$. With $|D|=n^2$ (where the protocol is correct with constant probability) an eavesdropper needs order $n^2$ queries, against $n$ for each honest party.
--
--   **Formalization Note** Probabilities are normalized counts over finite types (`prob`, $0$ on an empty type); the random oracle is a uniform element of the finite function type. Query bounds hold on every path of the adversary's oracle tree, counted with repetition; adversaries are otherwise unbounded with finite coins.
-- source:
--   R. C. Merkle, Secure communications over insecure channels, CACM 21(4), 1978, https://doi.org/10.1145/359460.359473; B. Barak, M. Mahmoody-Ghidary, Merkle puzzles are optimal, CRYPTO 2009, https://eprint.iacr.org/2008/032, §1 (the scheme in the random-oracle model)

import Mathlib
import Definitions.hex_e7.hex_c7.Def_CityROM

namespace CityROM

/-- **Merkle puzzles: security against eavesdroppers.** Every eavesdropper making at most
`q < |D|` queries to the random oracle outputs Alice's key with probability at most
`(q + 1) / (|D| − q)`, independently of `n` and `|R|`. -/
theorem merkle_secure {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    {n : ℕ} (q : ℕ) (hq : q < Fintype.card D)
    (E : OAdv ((Fin n → R) × Option (Fin n)) D R D) (hE : E.Bounded q) :
    mpEve E ≤ ((q : ℝ) + 1) / ((Fintype.card D : ℝ) - q) := by
  sorry

end CityROM
