-- Prove2me | Theorems.hex_f8.hex_a6.Thm_QRandSelfRed_lemma_4_6
-- name    : QRandSelfRed.lemma_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:33.143466+00:00
-- url     : https://prove2.me/theorems/f8a6ff87-40e7-5d89-a7cd-d4470363ff2c
-- title:
--   Lemma 4.6 — one-sided coherent bad-node flagging circuit with Õ(K log 1/η) U_𝒪, Õ((Kn + b√(nκ)) log 1/η) U_M queries and time Õ((KT + Ψ) log 1/η)
-- statement:
--   There is a universal constant $C$ such that for every finite field ($q=|\mathbb F|$), $n$, $b,\kappa\in[n]$, $t\ge1$, $R$, $0<\eta<1$, $x$, list $G$ and table $\Omega$ for $G$, with $K=q^{|G|}R$, there is one circuit (fixed before $M$ and $\mathcal O$; with its layout, an injective encoding of tree nodes in a node register, and a flag wire) such that for every $M$, $\mathcal O$ and node $u$, run on $|u\rangle|0\rangle$: if $u$ is not bad (Definition 4.3, selected values $y_u=\mathrm{Select}(v_u,\mathcal L_{G,\Omega}(v_u))$) the flag has probability zero, and if $u$ is bad it has probability $\ge1-\eta$. The circuit makes no $U_{\mathcal O}^\dagger$ query, at most $C\,K\log_2(2/\eta)\,\mathrm{pl}$ queries to $U_{\mathcal O}$, at most $C(Kn+b\sqrt{n\kappa})\log_2(2/\eta)\,\mathrm{pl}$ queries to $U_M$, and for every $T\ge n$ runs in time at most $C(KT+\Psi(n,b,\kappa))\log_2(2/\eta)\,\mathrm{pl}$, where $\mathrm{pl}=(\log_2(2+n+q+2^t+K+1/\eta))^C$.
--
--   Differences from the source:
--   - reading: "there is a coherent one-sided flagging circuit B^{G,Ω}_bad(η)" for fixed G, Ω → one circuit for each (n, 𝔽, b, κ, t, R, η, x, G, Ω), fixed before M and 𝒪, with a node register in an injective encoding chosen by the circuit; reason: G, Ω, x are public data held as classical controls (pp. 15-16); M and 𝒪 enter only through query gates
--   - reading: Õ(·) in the resource bounds → polylog factor (log₂(2 + n + q + 2^t + K + 1/η))^C; reason: Õ hides polylog(n, q, 1/ε, 1/η); t = O(log(1/ε)) and log K = polylog(q, 1/ε) in the paper's use
--   - reading: the factor log(1/η) with η ∈ (0,1) → log₂(2/η) = 1 + log₂(1/η); reason: log(1/η) → 0 as η → 1 while any procedure makes at least one query; the additive 1 is the usual convention and changes nothing for η ≤ 1/2
--   - reading: standard uniform quantum oracle circuit model with U_M, U_𝒪 (Section 3.4) → circuits of arbitrary one- and two-qubit unitaries and query gates on bit registers (field and index encodings chosen by the algorithm, identity on non-code strings), measurements deferred to the end, classical randomness as a uniform seed over finitely many circuits; time = elementary gates + U_M queries + T per U_𝒪 query; reason: the paper's model up to constant factors (deferred measurement); the field is a public parameter and a standard representation of it is part of the algorithm
--   - encoding: input oracles U_M and U_𝒪 only (no inverse access outside Appendix B) → circuits with nAdj = 0 (no use of the adjoint of the second slot); reason: the second slot also allows the adjoint, needed for Theorem B.1; requiring zero adjoint uses is exactly the Section 4 oracle set
--   - reading: every O(·), Õ(·) and the exponent O(log(1/ε)) → one universal constant C > 0 chosen before every parameter: Õ(f) ≤ C·f·(log₂(2 + X))^C with X the sum of the parameters whose logarithms are hidden, and (q/ε)^{O(log 1/ε)} ≤ (q/ε)^{C·log₂(1/ε)}; reason: Section 3 (p. 12): Õ hides polylogarithmic factors in n, q, 1/ε and the inverse error parameters; universal constants are the paper's convention
--   - encoding: t from Lemma 3.1 → any t ≥ 1; reason: every t of the paper is ≥ 1
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Lemma 4.6, p. 23

import Definitions.hex_b5.hex_39.Def_QRandSelfRed_Tree
import Definitions.hex_9a.hex_e4.Def_QRandSelfRed_Oracle

namespace QRandSelfRed

open Matrix

/-- **Lemma 4.6** (arXiv:2609.39823v1, Lemma 4.6, p. 23). "Fix `G` and `Ω`, let `K = q^{|G|}R`,
and define the ideal local predicate `P^{G,Ω}_bad(u) = 1 ⟺ u` is bad in the sense of
Definition 4.3. For every `η ∈ (0, 1)`, there is a coherent one-sided flagging circuit
`B^{G,Ω}_bad(η)` for this predicate. On a clean input `|u⟩|0⟩`, it has no false positives:
`P^{G,Ω}_bad(u) = 0 ⟹ ‖Π_flag B^{G,Ω}_bad(η)|u⟩|0⟩‖² = 0`, and it raises the flag with high
probability on bad nodes: `P^{G,Ω}_bad(u) = 1 ⟹ ‖Π_flag B^{G,Ω}_bad(η)|u⟩|0⟩‖² ≥ 1 − η`. …
The resource bounds for one call to the flagging circuit are queries to `U_𝒪`: `Õ(K log(1/η))`;
queries to `U_M`: `Õ((Kn + b√(nκ)) log(1/η))`; time: `Õ((KT + Ψ(n, b, κ)) log(1/η))`."

With one universal `C`: for every field, `n`, `b, κ ∈ [n]`, `t ≥ 1`, `R`, `η ∈ (0,1)`, `x`, `G`
and table `Ω`, there is one circuit (fixed before `M` and `𝒪`; with its layout, an injective
encoding of the tree nodes in a node register and a flag wire outside it) such that for every
`M`, `𝒪` and node `u`, run on `|u⟩|0⟩`: the flag has probability `0` if `u` is not bad and
`≥ 1 − η` if `u` is bad (selected values `y_u = Select(v_u, ℒ_{G,Ω}(v_u))`); the circuit makes
no `U_𝒪†` query, at most `C K log₂(2/η) polylog` `U_𝒪`-queries, at most
`C (Kn + b√(nκ)) log₂(2/η) polylog` `U_M`-queries, and runs in time
`≤ C (KT + Ψ(n,b,κ)) log₂(2/η) polylog` for every `T ≥ n`, where
`polylog = (log₂(2 + n + q + 2^t + K + 1/η))^C`. -/
theorem lemma_4_6 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (n b κ t R : ℕ) (η : ℝ)
        (x : Fin n → 𝔽) (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) (Ω : Table 𝔽 n G.length t R),
        1 ≤ b → b ≤ n → 1 ≤ κ → κ ≤ n → 1 ≤ t → 0 < η → η < 1 →
        ∃ (L : FieldLayout 𝔽 n) (W nl : ℕ) (nenc : Node (treeHeight n b) → Fin nl → Bool),
          Function.Injective nenc ∧
          ∃ (inp : Fin nl ↪ Fin W) (flag : Fin W) (Cc : Circ W (MWires L) (OWires L)),
            flag ∉ Set.range inp ∧ Cc.nAdj = 0 ∧
            (Cc.nO : ℝ) ≤ C * ((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ) * logInv η *
              polylog C ((n : ℝ) + Fintype.card 𝔽 + (2 : ℝ) ^ t +
                ((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ) + 1 / η) ∧
            (Cc.nM : ℝ) ≤ C * (((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ) * n +
                b * Real.sqrt ((n : ℝ) * κ)) * logInv η *
              polylog C ((n : ℝ) + Fintype.card 𝔽 + (2 : ℝ) ^ t +
                ((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ) + 1 / η) ∧
            (∀ T : ℕ, n ≤ T →
              (Cc.time T : ℝ) ≤ C * (((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ) * T +
                  Psi n b κ) * logInv η *
                polylog C ((n : ℝ) + Fintype.card 𝔽 + (2 : ℝ) ^ t +
                  ((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ) + 1 / η)) ∧
            ∀ (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽))
              (u : Node (treeHeight n b)),
              (¬ IsBad M x b (selLabel M O G Ω x b) u →
                outProb (Circ.run (UMmat L M) (UOmat L O) Cc (loadStr inp (nenc u)))
                  (fun s => s flag = true) = 0) ∧
              (IsBad M x b (selLabel M O G Ω x b) u →
                outProb (Circ.run (UMmat L M) (UOmat L O) Cc (loadStr inp (nenc u)))
                  (fun s => s flag = true) ≥ 1 - η) := by sorry
