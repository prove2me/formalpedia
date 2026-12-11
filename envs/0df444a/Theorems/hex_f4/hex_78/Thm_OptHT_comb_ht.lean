-- Prove2me | Theorems.hex_f4.hex_78.Thm_OptHT_comb_ht
-- name    : OptHT.comb_ht
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:19.365401+00:00
-- url     : https://prove2.me/theorems/f478f61a-660b-531b-af91-040fee4c2eb3
-- title:
--   Theorem 8.8: CombHT, oblivious hash table with linear Build for shuffled inputs
-- statement:
--   Let $\ell=\lfloor\log_2\lambda\rfloor$, $L=\lceil\log_2n\rceil$. For all $w,n,\lambda$ with $\lambda\ge2^{16}$, $n\ge\ell^{11}$, $32n\le2^w$ and $w\ge(10(\lfloor\log_2\ell\rfloor+1))^4$, there is a hash-table machine with $1024$ word registers and a fuel bound such that in every completed run Build and Extract each make at most
--   $$2^{1150}\,n\Bigl(1+\frac{L}{\ell^2}\Bigr)$$
--   memory accesses, each Lookup at most $2^{1150}(\ell+1)$ (a constant number of cells plus scans of two stashes of size $O(\log\lambda)$), and which is $n^2\ell^{-\ell/2}$-statistically secure, i.e. error $n^2\lambda^{-\Omega(\log\log\lambda)}$ (Functionality 4.7, shuffled input, non-recurrent lookups), in the random-oracle model.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Theorem 8.8, Construction 8.7, Appendix C.5

import Mathlib
import Definitions.hex_6e.hex_7f.Def_OblivHT

namespace OptHT

open OblivRAM OblivHT

/-- **CombHT (Theorem 8.8), explicit constants.** Let `ℓ = ⌊log₂ λ⌋` with `λ ≥ 2^16`,
`n ≥ ℓ^11`, `32 n ≤ 2^w`, and `w ≥ (10 (⌊log₂ ℓ⌋ + 1))^4` (packing for bins of size
`ℓ^9`). There is a hash-table machine with `1024` registers whose `Build` and `Extract`
cost at most `2^1150 · n · (1 + ⌈log₂ n⌉ / ℓ²)`, each `Lookup` at most `2^1150 · (ℓ + 1)`
(O(1) cells plus scans of two stashes of size O(log λ)), and which is
`n² · ℓ^(-ℓ/2)`-statistically secure (i.e. `n² λ^(-Ω(log log λ))`) in the random-oracle
model for shuffled inputs and non-recurrent lookups. -/
theorem comb_ht (w n lam : ℕ) (hlam : 2 ^ 16 ≤ lam) (hn : (Nat.log 2 lam) ^ 11 ≤ n)
    (hnw : 32 * n ≤ 2 ^ w) (hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w) :
    ∃ (M : Machine w 1021) (fuel : ℕ),
      HTCost n M fuel
        (2 ^ 1150 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
        (2 ^ 1150 * ((Nat.log 2 lam : ℝ) + 1))
        (2 ^ 1150 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2)) ∧
      HTSecure n M fuel
        ((n : ℝ) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹) := by
  sorry

end OptHT
