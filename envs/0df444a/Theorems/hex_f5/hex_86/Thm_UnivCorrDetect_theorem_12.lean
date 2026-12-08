-- Prove2me | Theorems.hex_f5.hex_86.Thm_UnivCorrDetect_theorem_12
-- name    : UnivCorrDetect.theorem_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:33.103064+00:00
-- url     : https://prove2.me/theorems/f586664e-94c2-5e2d-af44-153fee578b53
-- title:
--   Theorem 12 — universal wiretap channel coding with unknown shared-randomness assistance (corrected: key-averaged secrecy criterion of Eqs. (81)–(83))
-- statement:
--   Let $\mathcal X$ be a finite alphabet, $B$, $E$ finite-dimensional systems, and $R_1,R_2$ real rates. There is a single sequence of shared-randomness-assisted wiretap codes with $M_n=\lceil2^{n(R_1-R_2)}\rceil$ messages and $K_n=\lceil2^{nR_2}\rceil$ keys. It depends on neither the channel nor the distribution of the shared randomness. Fix any wiretap channel $W:x\mapsto\rho^x_{BE}$ and any distribution $p$ on $\mathcal X$ with $R_1<I(X:B)_\rho$ and $R_2>I(X:E)_\rho$, $\rho_{XBE}=\sum_xp(x)|x\rangle\langle x|\otimes\rho^x_{BE}$. For all $\varepsilon_e,\varepsilon_s>0$ and all large $n$:
--   $$1-\mathbb E_S\operatorname{Tr}[\Lambda^S_m\rho^{f_n(m,\kappa,S)}_{B^n}]\le\varepsilon_e\ \ \forall m,\kappa,\qquad \mathbb E_S\Big\|\frac1{K_n}\sum_\kappa\rho^{f_n(m,\kappa,S)}_{E^n}-\rho_E^{\otimes n}\Big\|_1\le\varepsilon_s\ \ \forall m,$$
--   where $S$ is $k_n$ i.i.d. samples of $p$, known to Alice, Bob and Eve.
--
--   Differences from the source:
--   - correction: secrecy E_S‖ρ^{f(m,k,S)}_{E^n} − ρ_E^{⊗n}‖₁ ≤ ε_s for each fixed key k (Definition 11, Eq. (71)) → key-averaged E_S‖(1/K)Σ_k ρ^{f(m,k,S)}_{E^n} − ρ_E^{⊗n}‖₁ ≤ ε_s; reason: the proof bounds exactly the key-averaged state (Eqs. (81)–(83)). The fixed-key criterion fails: if ρ^x_E = |x⟩⟨x| and p is not a point mass, then for every code and fixed (m,k,s) Eve's state is a pure classical string while ρ_E^{⊗n} is mixed, so the fixed-key quantity is ≥ 2(1 − max_{x^n} p^n(x^n)) → 2, although R2 > I(X:E)_ρ = H(p) can be met
--   - correction: ρ_XBE := Σ_x p(x) ρ^x_BE (Theorem 12) → Σ_x p(x)|x⟩⟨x| ⊗ ρ^x_BE (cq marginals ρ_XB, ρ_XE); reason: typo: I(X:B)_ρ needs the classical register; Eq. (84) and Section IV write the |x⟩⟨x|
--   - reading: reliability 1 − E_S Tr[Λ^S_m ρ^{f(m,S)}_{B^n}] ≤ ε_e (key omitted) → for every message m and every key κ; reason: f takes the key as an argument (Definition 11); the proof decodes every pair (m,k)
--   - generalization: achievable rate R1 − R2 > 0 → any reals R1, R2; reason: for R1 − R2 ≤ 0 there is one message and only secrecy is required, which the same construction gives; for R1 − R2 > 0 it is the printed theorem
--   - reading: rate R1 − R2 (and key rate R2) with 2^(n·rate) messages → ⌈2^(n·rate)⌉ messages (msgCount); reason: rates are real; the ceiling gives at least 2^(n·rate) messages and agrees whenever 2^(n·rate) is an integer
--   - reading: shared randomness sampled from p, code fixed independently of W and p → S = k_n i.i.d. samples of p; (k_n, f_n, Λ_n) chosen before W and p; reason: as in Theorem 10
--   - encoding: I(A:B)_ρ := D(ρ_AB‖ρ_A⊗ρ_B) (Eq. (5)) → S(A)+S(B)−S(AB) in bits (published DattaDiscord.mutualInfo); reason: the paper's own identity (5); equal for every state
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Theorem 12, p. 12; Eqs. (81)–(83), pp. 13–14

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic
import Definitions.hex_3d.hex_bd.Def_UnivCorrDetect_WiretapCode
import Definitions.hex_8e.hex_0c.Def_DattaDiscord_mutualInfo

namespace UnivCorrDetect

/-- arXiv:2609.29954v1, Theorem 12, p. 12 (corrected: key-averaged secrecy criterion of
Eqs. (81)–(83)). Universal wiretap channel coding with unknown shared-randomness assistance: for
finite `X`, `B`, `E` and rates `R₁`, `R₂` there is one sequence of shared-randomness-assisted
wiretap codes with `⌈2^{n(R₁−R₂)}⌉` messages and `⌈2^{nR₂}⌉` keys, chosen without knowledge of
the channel or of `p`, such that for every wiretap channel `W : X → D(H_B ⊗ H_E)` and every
distribution `p` on `X` with `R₁ < I(X:B)_ρ` and `R₂ > I(X:E)_ρ`
(`ρ_{XBE} = Σ_x p(x)|x⟩⟨x| ⊗ ρ^x_{BE}`), for every `ε_e, ε_s > 0` and all large `n`:
Bob's error is at most `ε_e` for every message and key, and the key-averaged leakage
`E_S ‖(1/K) Σ_κ ρ_{E^n}^{f(m,κ,S)} − ρ_E^{⊗n}‖₁` is at most `ε_s` for every message. -/
theorem theorem_12 (X B E : Type) [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] (R₁ R₂ : ℝ) :
    ∃ code : (n : ℕ) → WiretapCode X B n (msgCount (R₁ - R₂) n) (msgCount R₂ n),
      ∀ (W : X → Matrix (B × E) (B × E) ℂ) (p : X → ℝ),
        (∀ x, QAlgorithms.IsDensityMatrix (W x)) → IsProbVec p →
        R₁ < DattaDiscord.mutualInfo (cqState p fun x => QAlgorithms.traceRight (W x)) →
        DattaDiscord.mutualInfo (cqState p fun x => QAlgorithms.traceLeft (W x)) < R₂ →
        ∀ εe : ℝ, 0 < εe → ∀ εs : ℝ, 0 < εs → ∃ N₀ : ℕ, ∀ n ≥ N₀,
          (∀ m κ, (code n).decError p W m κ ≤ εe) ∧ (∀ m, (code n).leakage p W m ≤ εs) := by sorry

end UnivCorrDetect
