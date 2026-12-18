-- Prove2me | Theorems.hex_db.hex_6b.Thm_QAdvOpNorm_lemma_A_2
-- name    : QAdvOpNorm.lemma_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:08.782061+00:00
-- url     : https://prove2.me/theorems/db6b0c50-e556-5924-88fe-714fc94d0028
-- title:
--   Lemma A.2: a square-root size-cutoff bound makes a decision game (1/2, ∆/(1 + ⌈log₂ r⌉))-diffuse with τ′ = 4τ_T, κ′ = 12κ
-- statement:
--   Fix an integer $T\ge0$. For a decision game $G$ (QROM or QRPM) put $r:=\max\{1,2(T_{\mathrm{Sample}}+T+T_{\mathrm{Verify}})\}$. Suppose $\tau_T\ge0$, $\kappa>0$ and $\Delta>0$ are such that for every $T$-query online algorithm and every integer $P\ge0$, $\|\Pi_{\le P}M_E\Pi_{\le P}\|_{op}\le\tau_T+\kappa\sqrt{P/\Delta}$ (26). Then $G$ is $(1/2,\Delta/(1+\lceil\log_2r\rceil))$-diffuse at query budget $T$ with parameters $\tau'_T:=4\tau_T$ and $\kappa':=12\kappa$.
--
--   Differences from the source:
--   - encoding: oracle queries of Sample, Query, Verify, the online and offline algorithms (standard or phase form) → phase-oracle queries |z⟩ ↦ ω_m^{u H(x)}|z⟩ whose query (x, u) is read off the basis state by a label map; an oracle value is written into a register by a phase query on a Fourier-prepared register followed by the inverse QFT; reason: the paper works with phase oracles throughout (p. 10, "From now on, O denotes the phase-oracle query", Lemma 2.1); a label-map query is one query (compute the labels, query, uncompute); same experiments
--   - encoding: a game G = (Sample, Query, Verify) run on registers initialized to |0⟩ with randomness and measurements purified (pp. 13, 15) → Game: challenger register C and public register Pub (challenge, answer, Query registers) started in a unit vector init (purified coins), Sample and Verify circuits with exactly T_Sample and T_Verify queries, one Query call = one query (response label 0 for a call that makes no query), the verification bit V as a predicate win of the final basis state; G.WF = unit init and unitary circuits; reason: the purified form of the paper's operational game (p. 15); the predicate is the bit Verify writes to V, Π = |1⟩⟨1|_V
--   - reading: an online algorithm making at most T queries through Query^H → OnlineAlg: t ≤ T Query calls interleaved with unitaries on Pub ⊗ A ⊗ W (any finite workspace W), each call optionally controlled on a classical predicate of A ⊗ W; reason: Lemma 4.3 (p. 21) simulates a salted call by "at most one controlled query to Query^{H_s}", so the paper's base-game adversaries include controlled calls; for the concrete games (Query = phase oracle, and Yao's box) a controlled call is a call with response label 0 on the off branch
--   - encoding: δ/ε^QAI and δ/ε^BF as suprema of Pr[A wins] or |Pr[A wins] − 1/2| over adversaries (p. 14) → advQAI / advBF: sSup of advOf kind (winning probability computed by running the purified experiment) over well-formed adversaries; S-qubit advice = density matrices ρ_H on (ℂ²)^{⊗S}; BF: any finite A, Z, flag B = Bool, at most P offline queries, postselection on B = 0 with positive probability; reason: the sets are nonempty (an adversary with no queries exists) and bounded by 1, so sSup is the supremum; the winning probability is defined by the experiment, not through E^H
--   - encoding: Λ = Σ_{j=1}^{N} jΠ_{=j} (functions), Λ^perm = Σ_{j=1}^{N−1} jΠ^perm_{=j} → BaseModel.Lam = Σ_{j=0}^{N} j Π_{=j}; reason: the j = 0 term vanishes and Π^perm_{=N} = 0 because L^perm_{N−1} is the whole space; same operator
--   - reading: "a universal constant κ > 0, and a constant ∆ > 0 determined by G" → κ > 0 and Δ > 0 arbitrary reals (universally quantified); reason: the qualifiers name where the constants come from; the implication holds for every such κ, Δ
--   - encoding: ⌈log₂ r⌉, r ≥ 1 → Nat.clog 2 r; reason: Nat.clog 2 r = ⌈log₂ r⌉ for every natural r ≥ 1
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Lemma A.2, p. 33

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Lemma A.2 (arXiv:2609.37467v1, p. 33). Fix an integer `T ≥ 0`. For a decision game
`G = (C)` (QROM or QRPM) put `r := max{1, 2(T_Sample + T + T_Verify)}`. Suppose `τ_T ≥ 0`,
`κ > 0` and `∆ > 0` are such that for every `T`-query online algorithm and every integer `P ≥ 0`,
`‖Π_{≤P} M_E Π_{≤P}‖_op ≤ τ_T + κ√(P/∆)` (26). Then `G` is `(1/2, ∆/(1 + ⌈log₂ r⌉))`-diffuse at
query budget `T` with parameters `τ′_T := 4τ_T`, `κ′ := 12κ` (`⌈log₂ r⌉ = Nat.clog 2 r`). -/
theorem lemma_A_2 (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (hd : G.kind = .decision)
    (T : ℕ) (τ κ Δ : ℝ) (hτ : 0 ≤ τ) (hκ : 0 < κ) (hΔ : 0 < Δ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (alg : OnlineAlg G.Pub T A), alg.WF →
      ∀ P : ℕ, sizeNorm (Ω.projLe P) (purOp G alg) ≤ τ + κ * Real.sqrt (P / Δ)) :
    IsDiffuse Ω G T (1 / 2) (Δ / (1 + (Nat.clog 2 (max 1 (G.r T)) : ℝ)))
      (4 * τ) (12 * κ) := by sorry

end QAdvOpNorm
