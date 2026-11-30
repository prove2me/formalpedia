-- Prove2me | Theorems.hex_de.hex_86.Thm_CentralStrQ_lemma_9_15
-- name    : CentralStrQ.lemma_9_15
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:17:06.662241+00:00
-- url     : https://prove2.me/theorems/de8687ac-c32c-5b9c-a52b-8cbd0aff47af
-- title:
--   Lemma 9.15 — equal periodic windows have equal preceding symbols
-- statement:
--   Let $T\in\Sigma^N$ and $\tau\in[1\,.\,.\,\lfloor N/3\rfloor]$, and put $\ell=3\tau-1$. Recall that $\mathsf{R}(\tau,T)=\{i\in[1\,.\,.\,N-3\tau+2] : \mathrm{per}(T[i\,.\,.\,i+3\tau-1))\le\tau/3\}$ is the set of $\tau$-periodic positions (Definition 3.38), where $\mathrm{per}$ denotes the smallest period. Let $j,p\in[2\,.\,.\,N-\ell+1]$ satisfy $j-1,\,p-1\in\mathsf{R}(\tau,T)$ and
--   $$
--   T[j\,.\,.\,j+\ell)=T[p\,.\,.\,p+\ell).
--   $$
--   Then $T[j-1]=T[p-1]$.
--
--   Combined with Lemma 9.5, this shows that inside a run of periodic positions the PLCP values of at least $\ell$ decrease by exactly one from one position to the next, except near the left ends of the runs (Proposition 9.16).
--
--   Differences from the source:
--   - encoding: $\tau\in[1\,.\,.\,\lfloor N/3\rfloor]$ → $1\le\tau$ and $3\tau\le N$; $\mathsf{R}(\tau,T)$ → the platform definition `periodicPositions`; reason: same sets
--   - encoding: strings in $\Sigma^N$ with 1-based positions → lists over a linearly ordered type, 1-based access; reason: a Lean convention; same instances
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 9.15, p.171 (PDF p.172)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_a5.hex_c0.Def_CentralStrQ_SyncSet

set_option autoImplicit false

namespace CentralStrQ

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 9.15, p.171 (PDF p.172): "Let T ∈ Σ^N and τ ∈ [1..⌊N/3⌋], and denote ℓ = 3τ − 1. Let j, p ∈ [2..N − ℓ + 1] satisfy
j − 1, p − 1 ∈ R(τ, T) (Definition 3.38) and T[j..j + ℓ) = T[p..p + ℓ). Then T[j − 1] = T[p − 1]."

**Formalization Note.** `τ ∈ [1..⌊N/3⌋]` is `1 ≤ τ ∧ 3τ ≤ N`; `ℓ = 3τ − 1` is written out, and
`[2..N − ℓ + 1]` is `Finset.Icc 2 (N − (3τ − 1) + 1)`. `R(τ, T)` is the platform's
`periodicPositions τ T`. Positions are 1-based (`T[x]` is `T[x − 1]?`). -/
theorem lemma_9_15 {α : Type} [LinearOrder α] (T : List α) (τ : ℕ) (hτ : 1 ≤ τ)
    (hτN : 3 * τ ≤ T.length) (j p : ℕ)
    (hj : j ∈ Finset.Icc 2 (T.length - (3 * τ - 1) + 1))
    (hp : p ∈ Finset.Icc 2 (T.length - (3 * τ - 1) + 1))
    (hjR : j - 1 ∈ periodicPositions τ T) (hpR : p - 1 ∈ periodicPositions τ T)
    (heq : factor T j (j + (3 * τ - 1)) = factor T p (p + (3 * τ - 1))) :
    T[j - 2]? = T[p - 2]? := by sorry

end CentralStrQ
