-- Prove2me | Theorems.hex_ec.hex_de.Thm_BNSNoisyChannel_observed_ge_unobserved
-- name    : BNSNoisyChannel.observed_ge_unobserved
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:50:40.98695+00:00
-- url     : https://prove2.me/theorems/ecdebf00-e133-52e3-a37d-20476eeec0e2
-- title:
--   Observation never lowers the bound (Sec. XI B, Eq. (11.33)) (corrected: (11.32) holds with $\ge$; $\mathcal N=\sum_m\mathcal N_m$ in (11.29))
-- statement:
--   Let $\mathcal N_m$ ($m$ in a finite set $M$) be quantum operations from $\mathbb C^c$ to $\mathbb C^o$ with $\mathcal N=\sum_m\mathcal N_m$ trace-preserving, and $\mathbb C^s$ a finite-dimensional source space. Then the limits $C(\mathcal N)$ of (9.12) and $C(\{\mathcal N_m\})$ of (11.21), both with encodings from $H_s^{\otimes n}$, exist and
--   $$C(\mathcal N)\le C(\{\mathcal N_m\})\qquad(11.33).$$
--   Indeed, for every $n$, every density operator $\rho$ on $H_s^{\otimes n}$ and every trace-preserving encoding $\mathcal C$,
--   $$I(\rho,\mathcal N^{\otimes n}\circ\mathcal C)\le\sum_{\vec m\in M^n}\operatorname{tr}\big((\mathcal N_{\vec m}\circ\mathcal C)(\rho)\big)\,I(\rho,\mathcal N_{\vec m}\circ\mathcal C)\qquad(11.32,\ \text{corrected}).$$
--
--   Differences from the source:
--   - correction: (11.32) Σ_m⃗ tr(...) I(rho, N_m⃗ o C_n)/n <= I(rho, N^{tensor n} o C_n)/n → I(rho, N^{tensor n} o C) <= Σ_m⃗ tr((N_m⃗ o C)(rho)) I(rho, N_m⃗ o C); reason: the generalized convexity theorem (7.24), which the paper cites for (11.32), gives this direction, and (11.33) needs it. Counterexample to the printed direction: the teleportation channel of Sec. XI with n = 1, C = id, rho = I/2: left side 1 (each N_m is a multiple of a unitary), right side I(I/2, N) = 1 − 2 = −1
--   - correction: (11.29) N = Σ_m N_M → N = Σ_m N_m; reason: typo: the summation index is m; the text before (11.29) says N describes the same channel without observation
--   - generalization: N_m on H_c → N_m from C^c to C^o; reason: the paper's results hold for different input and output spaces (p. 14); o = c is the paper's case
--   - reading: maximization over 'C_n, rho' in (11.30), (11.31) → rho ranges over density operators on the source space H_s^{tensor n}, H_s arbitrary, in both bounds; reason: the encodings of the n-codes map H_s^{tensor n} to H_c^{tensor n}; H_s = H_c is a special case
--   - encoding: tr(...) I(...) with zero trace → the product with the zero trace, i.e. 0; reason: (7.3) is undefined there and such a term has weight 0
--   - encoding: max over the inputs (and encodings) → sSup of the set of attained values; reason: the set is nonempty and bounded above by n log2 dim, and the paper's max is attained (compact set, p. 24), so sSup is the same number
--   - encoding: C = lim_n C_n/n → the bound is the limsup of C_n/n and the statement concludes that C_n/n converges to it; reason: a convergent sequence has its limsup as limit; no default value of a divergent limit enters the statement
--   - encoding: Hilbert spaces (standing assumption: finite-dimensional, nonzero) → finite types s, c with [Nonempty s] [Nonempty c]; reason: the paper's discrete channels have nonzero finite dimension (p. 3)
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Observation never lowers the bound (Sec. XI B, Eq. (11.33)), p. 22

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. XI B, Eqs. (11.29)–(11.33), pp. 22–23 (corrected: (11.32) holds with `≥`): for quantum
operations `N_m` (`m ∈ M`, finite) with `N = Σ_m N_m` trace-preserving and every finite-dimensional
source space `ℂ^s`, the limits `C(N)` of (9.12) and `C({N_m})` of (11.21) exist and
`C(N) ≤ C({N_m})`; indeed `I(ρ, N^{⊗n} ∘ C) ≤ Σ_{m⃗} tr((N_{m⃗} ∘ C)(ρ)) I(ρ, N_{m⃗} ∘ C)` for every
`n`, density `ρ` on `H_s^{⊗n}` and trace-preserving `C`. -/
theorem observed_ge_unobserved {s c o M : Type} [Fintype s] [DecidableEq s] [Fintype c]
    [DecidableEq c] [Fintype o] [DecidableEq o] [Fintype M] [DecidableEq M] [Nonempty s]
    [Nonempty c] (N : M → Op c o) (hN : ∀ m, IsQuantumOperation (N m))
    (hsum : IsChannel (∑ m, N m)) :
    Tendsto (fun n : ℕ => capGeneralN s (∑ m, N m) n / n) atTop
      (𝓝 (capGeneral s (∑ m, N m))) ∧
    Tendsto (fun n : ℕ => obsCapN s N n / n) atTop (𝓝 (obsCap s N)) ∧
    capGeneral s (∑ m, N m) ≤ obsCap s N ∧
    ∀ (n : ℕ) (ρ : Matrix (Fin n → s) (Fin n → s) ℂ) (C : Op (Fin n → s) (Fin n → c)),
      IsDensity ρ → IsChannel C →
      coherentInfo ρ (tensorPow n (∑ m, N m) ∘ C) ≤ avgCoherentInfo N ρ C := by sorry

end BNSNoisyChannel
