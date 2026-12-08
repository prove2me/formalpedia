-- Prove2me | Theorems.hex_e7.hex_e2.Thm_BNSNoisyChannel_general_encodings
-- name    : BNSNoisyChannel.general_encodings
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:20.003357+00:00
-- url     : https://prove2.me/theorems/e7e23c20-0f29-5917-ad6d-0fa453e83206
-- title:
--   Theorem (general encodings, Sec. IX B) — $S(\Sigma)\le C(\mathcal N)=\lim_n\frac1n\max_{\rho,\mathcal C}I(\rho,\mathcal N^{\otimes n}\circ\mathcal C)$
-- statement:
--   Let $H_s=\mathbb C^s$ be a finite-dimensional source space and $\mathcal N$ a trace-preserving channel from $H_c=\mathbb C^c$ to $\mathbb C^o$. Then the limit
--   $$C(\mathcal N)=\lim_{n\to\infty}\frac{C_n}n,\qquad C_n=\sup_{\rho,\mathcal C}I(\rho,\mathcal N^{\otimes n}\circ\mathcal C)\quad(9.11)\text{–}(9.12),$$
--   exists, the supremum ranging over density operators $\rho$ on $H_s^{\otimes n}$ and trace-preserving encodings $\mathcal C:H_s^{\otimes n}\to H_c^{\otimes n}$. Moreover, for every source $\Sigma=(H_s,\{\rho_s^n\})$, every sequence of trace-preserving encodings $\mathcal C_n:H_s^{\otimes n}\to H_c^{\otimes n}$ and trace-preserving decodings $\mathcal D_n$ from the channel output $(\mathbb C^o)^{\otimes n}$ to $H_s^{\otimes n}$ with
--   $$\lim_{n\to\infty}F_e(\rho_s^n,\mathcal D_n\circ\mathcal N^{\otimes n}\circ\mathcal C_n)=1\qquad(9.13),$$
--   the entropy rate satisfies $S(\Sigma)=\limsup_nS(\rho_s^n)/n\le C(\mathcal N)$ (9.14).
--
--   Differences from the source:
--   - generalization: channel N on H_c with equal input and output spaces → N from C^c to an arbitrary finite output space C^o; reason: the paper states (p. 14) that all its results go through for different input and output spaces; o = c is the paper's case
--   - reading: C_n maximizes over 'all inputs rho to the encoding operation' (9.11) → rho ranges over density operators on the source space H_s^{tensor n}, H_s arbitrary; reason: the encodings of an n-code map H_s^{tensor n} to H_c^{tensor n} (Sec. VIII A, p. 14); the paper usually takes H_s = H_c, which is a special case
--   - encoding: max over the inputs (and encodings) → sSup of the set of attained values; reason: the set is nonempty and bounded above by n log2 dim, and the paper's max is attained (compact set, p. 24), so sSup is the same number
--   - encoding: C = lim_n C_n/n → the bound is the limsup of C_n/n and the statement concludes that C_n/n converges to it; reason: a convergent sequence has its limsup as limit; no default value of a divergent limit enters the statement
--   - encoding: sequences of codes indexed by n = 1, 2, ... → hypotheses on encodings and decodings for n >= 1; the state at n = 0 is unused; reason: the paper's sequences start at n = 1
--   - encoding: Hilbert spaces (standing assumption: finite-dimensional, nonzero) → finite types s, c with [Nonempty s] [Nonempty c]; reason: the paper's discrete channels have nonzero finite dimension (p. 3)
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Theorem (general encodings, Sec. IX B), p. 16

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. IX B, Theorem (general encodings), Eqs. (9.11)–(9.15), p. 16: for a finite-dimensional
source space `H_s = ℂ^s` and a trace-preserving channel `N` from `H_c = ℂ^c` to `ℂ^o`, the limit
`C(N) = lim_n C_n / n` of (9.12) exists, where `C_n = sup_{ρ, C} I(ρ, N^{⊗n} ∘ C)` over density
operators `ρ` on `H_s^{⊗n}` and trace-preserving encodings `C : H_s^{⊗n} → H_c^{⊗n}`; and for every
source `Σ = (H_s, {ρ_s^n})`, trace-preserving encodings `C_n` and trace-preserving decodings
`D_n : H_o^{⊗n} → H_s^{⊗n}` with `F_e(ρ_s^n, D_n ∘ N^{⊗n} ∘ C_n) → 1`,
`S(Σ) = limsup_n S(ρ_s^n)/n ≤ C(N)`. -/
theorem general_encodings {s c o : Type} [Fintype s] [DecidableEq s] [Fintype c] [DecidableEq c]
    [Fintype o] [DecidableEq o] [Nonempty s] [Nonempty c] (N : Op c o) (hN : IsChannel N) :
    Tendsto (fun n : ℕ => capGeneralN s N n / n) atTop (𝓝 (capGeneral s N)) ∧
    ∀ (src : QuantumSource s) (C : ∀ n : ℕ, Op (Fin n → s) (Fin n → c))
      (D : ∀ n : ℕ, Op (Fin n → o) (Fin n → s)),
      (∀ n, 1 ≤ n → IsChannel (C n)) → (∀ n, 1 ≤ n → IsChannel (D n)) →
      Tendsto (fun n : ℕ => entFidelity (src.state n) (D n ∘ tensorPow n N ∘ C n)) atTop (𝓝 1) →
      src.entropyRate ≤ capGeneral s N := by sorry

end BNSNoisyChannel
