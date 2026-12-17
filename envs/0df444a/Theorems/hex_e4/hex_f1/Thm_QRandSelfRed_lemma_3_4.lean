-- Prove2me | Theorems.hex_e4.hex_f1.Thm_QRandSelfRed_lemma_3_4
-- name    : QRandSelfRed.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:49.350165+00:00
-- url     : https://prove2.me/theorems/e4f1b878-583a-59b3-9793-2d3a422ac33b
-- title:
--   Lemma 3.4 — ℒ_{G,Ω}(v) is generated with exactly 2tK oracle calls, no entry query, in time Õ(KT)
-- statement:
--   There is a universal constant $C$ such that for every finite field $\mathbb F$ ($q=|\mathbb F|$), $n$, $t\ge1$, $R$, list $G$ of $d$ pairs, randomness table $\Omega$ for $G$ with $R$ trials, $v$, oracle $\mathcal O$, matrix $M$ and cost $T\ge n$ of one oracle call, with $K=q^dR$: the generation procedure of the proof outputs $\mathcal L_{G,\Omega}(v)$ with probability one, makes exactly $2tK$ calls to $\mathcal O$ and no entry query on every run, and runs in time at most $C\,t\,K\,T\,(\log_2(2+n+q+K))^C$.
--
--   Differences from the source:
--   - reading: running time / queries of a classical procedure → worst-case weighted count of the concrete CProg procedure in the unit-cost field-operation model (n operations per vector operation on 𝔽^n, one per sampled field element, T per oracle call, one per entry query); reason: the paper counts elementary (field) operations; the procedure is the one of the proof
--   - reading: time Õ(KT) → ≤ C·t·K·T·(log₂(2 + n + q + K))^C; reason: Õ hides polylog(n, q, 1/ε) and t = O(log(1/ε)) (the paper writes 2tK = Õ(K)); d ≤ log₂K
--   - reading: queries to U_𝒪 / U_M → oracle calls (`callO`) / entry queries; reason: list generation queries 𝒪 at classical points
--   - encoding: t from Lemma 3.1 (t ≥ log(1/ε)/2 + 1) → any t ≥ 1; reason: every t of the paper is ≥ 1; the lemma holds for all of them
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Lemma 3.4, p. 14

import Definitions.hex_c8.hex_0c.Def_QRandSelfRed_Classical

namespace QRandSelfRed

open Matrix

/-- **Lemma 3.4** (arXiv:2609.39823v1, Lemma 3.4, p. 14). "Let `K = q^d R`. Given `G`, `Ω`,
and `v`, the list `ℒ_{G,Ω}(v)` can be generated explicitly in time `Õ(KT)`. It uses
`2tK = Õ(K)` queries to `U_𝒪` and no queries to `U_M`."

`genListProg G Ω v` is the generation procedure of the proof (p. 14), in the unit-cost
field-operation model with cost `T` per oracle call. With one universal `C`: for every field,
`n`, `t ≥ 1`, `R`, list `G` (`d = |G|`), table `Ω` for `G`, vector `v`, oracle `𝒪`, matrix
`M` and `T ≥ n`: the procedure outputs `ℒ_{G,Ω}(v)` with probability one, makes exactly `2tK`
oracle calls and no entry query on every run, and runs in time
`≤ C · t · K · T · (log₂(2 + n + q + K))^C` (the `Õ` hides `t = O(log(1/ε))` and
`polylog(n, q, K)`). -/
theorem lemma_3_4 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n t R : ℕ}, 1 ≤ t →
        ∀ (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) (Ω : Table 𝔽 n G.length t R)
          (v : Fin n → 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)) (M : Matrix (Fin n) (Fin n) 𝔽)
          (T : ℕ), n ≤ T →
          (genListProg G Ω v).prob O (fun _ _ => true) M (· = candList O G Ω v) = 1 ∧
          (genListProg G Ω v).cost O (fun _ _ => true) M 1 0 0 0 =
            2 * t * (Fintype.card 𝔽 ^ G.length * R) ∧
          (genListProg G Ω v).cost O (fun _ _ => true) M 0 0 1 0 = 0 ∧
          ((genListProg G Ω v).cost O (fun _ _ => true) M T 0 1 1 : ℝ) ≤
            C * t * ((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ) * T *
              polylog C ((n : ℝ) + Fintype.card 𝔽 + ((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ))
          := by sorry
