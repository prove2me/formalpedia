-- Prove2me | Theorems.hex_fa.hex_eb.Thm_RecoveryStorage3SUM_FN_fn_query_prob
-- name    : RecoveryStorage3SUM.FN.fn_query_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:23.627751+00:00
-- url     : https://prove2.me/theorems/faeb458d-4393-48d5-b52a-173a29b136c7
-- title:
--   The inverter answers every query correctly except with probability $(N+2)^{-d}$
-- statement:
--   Let $f:[N]\to[N]$ with $N\ge1$, let $T,D\in\mathbb N$, and let $d$ be a real number with $d+1\le D$. Draw the coins of the inverter `RecoveryStorage3SUM_FN` independently and uniformly from $[P]$; there are $\ell(m+2t)$ of them in the rainbow regime and none otherwise. Then
--
--   $$\Pr\bigl[\exists\,y<N:\ \text{the answer to }y\text{ is wrong}\bigr]\le (N+2)^{-d}.$$
--
--   An answer to $y$ is right if it is a preimage of $y$ in $[N]$ when one exists, and $\bot$ otherwise.
--
--   This is the probabilistic half of Lemma 2.3. One rainbow table finds a fixed value with probability at least $mt/(8P)$, the tables are independent, and $\ell mt\ge 8P\lambda$, so a fixed value is missed with probability at most $e^{-\lambda}\le (N+2)^{-D}$. A union bound over the $N$ values concludes.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, Lemma 2.3 (Fiat–Naor), p.6, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf ; Fiat–Naor, SIAM J. Comput. 29(3), 1999, https://doi.org/10.1137/S0097539795280512

import Mathlib
import Definitions.hex_53.hex_30.Def_RecoveryStorage3SUM_FN
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws

set_option autoImplicit false

namespace RecoveryStorage3SUM.FN

open RecoveryStorage3SUM.Adaptive in
theorem fn_query_prob (N T D : ℕ) (f : ℕ → ℕ) (d : ℝ) (hN : 1 ≤ N) (hf : IsSelfMap N f)
    (hdD : d + 1 ≤ (D : ℝ)) :
    unifProb (Fintype.piFinset fun _ : Fin (numCoins (params N T D f)) =>
        Finset.range (params N T D f).P)
      (fun v => ∃ y < N, ¬ InvertsAt N f y
        (fnQuery N T D f (fun i => if h : i < numCoins (params N T D f) then v ⟨i, h⟩ else 0) y)) ≤
      ((N : ℝ) + 2) ^ (-d) := by sorry

end RecoveryStorage3SUM.FN
