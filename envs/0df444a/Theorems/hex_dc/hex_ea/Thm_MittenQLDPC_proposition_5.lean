-- Prove2me | Theorems.hex_dc.hex_ea.Thm_MittenQLDPC_proposition_5
-- name    : MittenQLDPC.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:39:55.639901+00:00
-- url     : https://prove2.me/theorems/dcea9638-7366-5edd-a704-b99855ad6b1c
-- title:
--   Proposition 5 — Euler lower bound on the planar thickness of a CSS Tanner graph
-- statement:
--   Let $T$ be the Tanner graph of a CSS code ($H_XH_Z^T=0$) on $n$ qubits with $m$ stabilizer generators $S_\alpha$ (the rows of $H_X$ and $H_Z$) and average check weight $\bar w=\frac1m\sum_\alpha|S_\alpha|$. Then $\theta(T)\ge\lceil\bar wm/(2(n+m-2))\rceil$ (J4). In particular, if the generators are independent (so $m=n-k$) and every $|S_\alpha|=w$, then $\theta(T)\ge\lceil w(1-r)/(2(2-r-2/n))\rceil$ with $r=k/n$ (J5).
--
--   Differences from the source:
--   - encoding: w̄ = (1/m) Σ_α |S_α| and the quotients in (J4)-(J5) → hypotheses m ≥ 1 and n + m ≥ 3, and n ≥ 1 for (J5); reason: they only exclude the cases where the displayed quotients are undefined (division by m, by n + m − 2 ≤ 0, by n)
--   - encoding: independent stabilizer generators, so that m = n − k → rank H_X = #rows of H_X and rank H_Z = #rows of H_Z; k = n − rank H_X − rank H_Z (cssDim); reason: independence of the X-type and of the Z-type generators; then m = n − k
--   - encoding: a graph is planar if it can be drawn in the plane without crossings; θ = least number of planar layers (Definition 28) → published combinatorial IsPlanar (rotation system with zero Euler defect per component); planarThickness = sInf of the t admitting a decomposition into t planar layers on the full vertex set; reason: combinatorial planarity is equivalent to plane embeddability for finite graphs; the set of t is nonempty for finite graphs
--   - encoding: ⌈·⌉ of a nonnegative real → Nat.ceil; reason: the quantities are nonnegative
-- source:
--   arXiv:2607.28795v2, Proposition 5, p. 89

import Mathlib
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_1f.hex_29.Def_MittenQLDPC_TannerThickness

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Proposition 5** (Tanner graph thickness lower bound, arXiv:2607.28795v2, p. 89). Let `T` be the
Tanner graph of a CSS code `(H_X, H_Z)` (`H_X H_Zᵀ = 0`) on `n` qubits with `m` stabilizer
generators `S_α` (the rows of `H_X` and `H_Z`), and `w̄ = (1/m) Σ_α |S_α|` the average check weight.
Then `θ(T) ≥ ⌈w̄ m / (2(n + m − 2))⌉` (J4). In particular, if the generators are independent (so
`m = n − k`) and every `|S_α| = w`, then `θ(T) ≥ ⌈w(1 − r) / (2(2 − r − 2/n))⌉` with `r = k/n` (J5).
(`m ≥ 1`, `n + m ≥ 3` and, for (J5), `n ≥ 1` make the displayed quotients defined.) -/
theorem proposition_5 {n mX mZ : Type*} [Fintype n] [Fintype mX] [Fintype mZ]
    [DecidableEq n] [DecidableEq mX] [DecidableEq mZ]
    (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2)) (hCSS : HX * HZᵀ = 0)
    (hm : 1 ≤ Fintype.card mX + Fintype.card mZ)
    (hnm : 3 ≤ Fintype.card n + Fintype.card mX + Fintype.card mZ) :
    ⌈((((∑ α, hammingNorm (HX α) + ∑ α, hammingNorm (HZ α) : ℕ) : ℝ) /
          ((Fintype.card mX + Fintype.card mZ : ℕ) : ℝ)) *
          ((Fintype.card mX + Fintype.card mZ : ℕ) : ℝ)) /
        (2 * ((Fintype.card n : ℝ) + ((Fintype.card mX + Fintype.card mZ : ℕ) : ℝ) - 2))⌉₊ ≤
      planarThickness (tannerGraph HX HZ) ∧
    ∀ w : ℕ, (∀ α, hammingNorm (HX α) = w) → (∀ α, hammingNorm (HZ α) = w) →
      HX.rank = Fintype.card mX → HZ.rank = Fintype.card mZ → 1 ≤ Fintype.card n →
      ⌈(w : ℝ) * (1 - (cssDim HX HZ : ℝ) / Fintype.card n) /
          (2 * (2 - (cssDim HX HZ : ℝ) / Fintype.card n - 2 / Fintype.card n))⌉₊ ≤
        planarThickness (tannerGraph HX HZ) := by sorry

end MittenQLDPC
