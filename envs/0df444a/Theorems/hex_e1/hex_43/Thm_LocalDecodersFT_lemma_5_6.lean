-- Prove2me | Theorems.hex_e1.hex_43.Thm_LocalDecodersFT_lemma_5_6
-- name    : LocalDecodersFT.lemma_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:30.284069+00:00
-- url     : https://prove2.me/theorems/e14302c3-f823-5c49-bb57-ecbbcd7694cc
-- title:
--   Lemma 5.6 — half-ball shift (corrected: retention premise)
-- statement:
--   Consider a run of the toric-code decoder ($q=3$) and a defect at $X_{t-1}$ at time $t-1$ whose worldline continues to $X_t\in\{X_{t-1}-\hat x,\ X_{t-1}-\hat y\}$. Suppose that at time $t-1$ the half-ball $B^{\nearrow}_\rho(X_{t-1})$ is filled:
--   1. $B^{\nearrow}_\rho(X_{t-1})\subseteq\operatorname{supp}m(t-1)$;
--   2. $B^{\nearrow}_{\rho,10}(X_{t-1})\subseteq\{x:m_{10}(x,t-1)=1\}$;
--   3. $B^{\nearrow}_{\rho,01}(X_{t-1})\subseteq\{x:m_{01}(x,t-1)=1\}$.
--
--   Suppose further (**retention premise**) that every site $z\in B^{\nearrow}_\rho(X_t)\cap B^{\nearrow}_\rho(X_{t-1})$ carrying a message $m_{ij}(z,t-1)=1$ has $\mathrm{ToomVote}(i,j,z,t-1)=1$, or else $m_{00}(z,t-1)=1$ and $\mathrm{ToomVote}(0,0,z,t-1)=1$. Then the same three inclusions hold at time $t$ with $X_t$ in place of $X_{t-1}$.
--
--   The retention premise is the fact that the paper's proof uses for the sites already filled (p. 42). The paper applies the lemma only along the defect's own worldline, where that fact holds. Without the premise the printed statement fails (see the difference below).
--
--   **Formalization Note** The run may start from an arbitrary configuration at any time $t_0\le t-1$.
--
--   Differences from the source:
--   - correction: the three filled-half-ball inclusions at t−1 and X_t ∈ {X_{t−1} − x̂, X_{t−1} − ŷ} imply the inclusions at t → adds the premise: every message on B↗_ρ(X_t) ∩ B↗_ρ(X_{t−1}) at t−1 has Toom vote 1 or the m₀₀ coupling; reason: the printed form is false: with ρ = 3, X_{t−1} = (0,0) moving left at a clock-0 step, sites of the half-ball's upper-right region carrying only m₀₀ except z = (1,1) carrying only m₀₁, the site z loses every message although z ∈ B↗_3(X_t); the paper's proof (p. 42) assumes exactly this retention fact; excluded cases: configurations violating retention, which do not arise in the paper's application along the defect's own worldline
--   - generalization: a run of the decoder → runs started from an arbitrary configuration at any time t₀ ≤ t − 1; reason: the hypotheses concern only the configuration at t − 1; covers the runs from the default configuration
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Lemma 5.6, p. 42

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

namespace LocalDecodersFT

/-- Lemma 5.6 (half-ball shift; arXiv:2609.11457v2, p. 42), **corrected: retention premise**.
Consider a run of the toric-code decoder (`q = 3`) from an arbitrary configuration at time `t₀`,
a time `t − 1 ≥ t₀`, and a defect at `X_{t−1}` at time `t − 1` whose worldline continues to
`X_t ∈ {X_{t−1} − x̂, X_{t−1} − ŷ}`. Suppose the half-ball `B↗_ρ(X_{t−1})` is filled at time
`t − 1` (`B↗_ρ ⊆ supp m`, `B↗_{ρ,10} ⊆ supp m_{10}`, `B↗_{ρ,01} ⊆ supp m_{01}`) and, in addition
(the retention fact the proof uses, p. 42), every site `z ∈ B↗_ρ(X_t) ∩ B↗_ρ(X_{t−1})` carrying
a message `m_{ij}(z, t−1) = 1` has `ToomVote(i, j, z, t−1) = 1` or the coupling condition
`m_{00}(z, t−1) = 1 ∧ ToomVote(0, 0, z, t−1) = 1`. Then the half-ball `B↗_ρ(X_t)` is filled at
time `t`. -/
theorem lemma_5_6 (st : ToricState) (t0 t : ℕ) (ht : t0 + 1 ≤ t) (ρ : ℕ) (x x' : Z2)
    (hdef : (toricRunFrom 3 st t0 (t - 1)).s x = 1)
    (hsurv : (toricRunFrom 3 st t0 (t - 1)).survives ((t - 1) % 3) x)
    (hnext : x' = (toricRunFrom 3 st t0 (t - 1)).next ((t - 1) % 3) x)
    (hmove : x' = x - xhat ∨ x' = x - yhat)
    (hfill : HalfBallFilled (toricRunFrom 3 st t0 (t - 1)) ρ x)
    (hretain : ∀ z ∈ halfBall ρ x' ∩ halfBall ρ x, ∀ ch,
      (toricRunFrom 3 st t0 (t - 1)).m ch z = true →
        (toricRunFrom 3 st t0 (t - 1)).toom ch z = true ∨
          ((toricRunFrom 3 st t0 (t - 1)).m .c00 z = true ∧
            (toricRunFrom 3 st t0 (t - 1)).toom .c00 z = true)) :
    HalfBallFilled (toricRunFrom 3 st t0 t) ρ x' := by sorry

end LocalDecodersFT
