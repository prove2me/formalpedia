-- Prove2me | Theorems.hex_e8.hex_c2.Thm_MPCRO_ka_attack
-- name    : MPCRO.ka_attack
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:54:40.543777+00:00
-- url     : https://prove2.me/theorems/e8c276f8-bf7d-5722-acd7-d39da565e766
-- title:
--   Key-agreement attack in the random oracle model
-- statement:
--   **Key-agreement attack in the random oracle model.** Let $P$ be a classical two-party random-oracle protocol (in the model of `KAQROM.ClassicalProtocol`) in which Alice and Bob make at most $n_A, n_B \ge 1$ oracle queries, and let $\mathrm{out}_A, \mathrm{out}_B$ be output functions of the parties' views. For every $0<\gamma<1$ there is a deterministic query algorithm $L$ on the public transcript $M$, with at most $20000\, n_A n_B/\gamma^3$ query steps, and a guess $g(M, L^H(M))$ such that
--   $$\Pr[g(M, L^H(M)) = \mathrm{out}_B] \;\ge\; \Pr[\mathrm{out}_A = \mathrm{out}_B] - \gamma .$$
--   This is the Impagliazzo–Rudich / Barak–Mahmoody attack (Theorem 4.12 of the paper) and follows from the Barak–Mahmoody learner `KAQROM.lemma_5_10`.
-- source:
--   Hoover, Persiano, Yeo, "On the (Quantum) Communication Complexity of Secure MPC from a Random Oracle", arXiv:2611.04052, Theorem 4.12 (due to Barak–Mahmoody), via KAQROM.lemma_5_10

import Definitions.hex_04.hex_fd.Def_KAQROM_ClassicalProtocol

namespace MPCRO

open KAQROM

theorem ka_attack {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg V : Type} [DecidableEq V]
    (P : ClassicalProtocol X ℓ Msg)
    (outA : P.RndA → List Msg → Transcript X ℓ → V)
    (outB : P.RndB → List Msg → Transcript X ℓ → V)
    (nA nB : ℕ) (hnA : 1 ≤ nA) (hnB : 1 ≤ nB)
    (hq : ∀ (H : Oracle X ℓ) (rA : P.RndA) (rB : P.RndB), 0 < P.pA rA → 0 < P.pB rB →
      (P.exec H rA rB).2.1.length ≤ nA ∧ (P.exec H rA rB).2.2.length ≤ nB)
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∃ (L : QueryTree (List Msg) X ℓ) (g : List Msg → Transcript X ℓ → V),
      (L.depth : ℝ) ≤ 20000 * nA * nB / γ ^ 3 ∧
      (∑ H : Oracle X ℓ, ∑ rA : P.RndA, ∑ rB : P.RndB,
          if outA rA (P.exec H rA rB).1 (P.exec H rA rB).2.1 =
              outB rB (P.exec H rA rB).1 (P.exec H rA rB).2.2
          then P.weight rA rB else 0) - γ ≤
        ∑ H : Oracle X ℓ, ∑ rA : P.RndA, ∑ rB : P.RndB,
          if g (P.exec H rA rB).1 (L.learned H (P.exec H rA rB).1) =
              outB rB (P.exec H rA rB).1 (P.exec H rA rB).2.2
          then P.weight rA rB else 0 := by
  sorry

end MPCRO
