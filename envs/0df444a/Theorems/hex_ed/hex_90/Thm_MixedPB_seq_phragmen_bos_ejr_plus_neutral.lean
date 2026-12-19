-- Prove2me | Theorems.hex_ed.hex_90.Thm_MixedPB_seq_phragmen_bos_ejr_plus_neutral
-- name    : MixedPB.seq_phragmen_bos_ejr_plus_neutral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:12:32.695177+00:00
-- url     : https://prove2.me/theorems/ed908e0b-c7e2-5d97-a126-aa460cb5f949
-- title:
--   Sequential Phragmén, BOS and EJR+ are neutral
-- statement:
--   Let $I$ and $I'$ be participatory budgeting instances on the same voters $N=\{1,\dots,n\}$ and the same project set $P$, related by a relabeling of the projects. That is, there is a bijection $\sigma:P\to P$ such that
--
--   1. every ballot is relabeled, $A'_i=\sigma(A_i)$ for every voter $i$;
--   2. every cost moves with its project, $c'(\sigma(p))=c(p)$ for every project $p$.
--
--   Let $B$ be a spending limit, $P_0\subseteq P$ a pre-selected set and $T\subseteq P$ a set of projects. Then:
--
--   1. if $T$ is an outcome of Sequential Phragmén on $I$ with limit $B$, initial voter loads $(\pi_i)$ and pre-selection $P_0$, then $\sigma(T)$ is an outcome of Sequential Phragmén on $I'$ with the same limit and loads and pre-selection $\sigma(P_0)$;
--   2. if $T$ is an outcome of the Budget-Oriented Sequential rule (BOS) on $I$ with limit $B$, initial voter budgets $(b_i)$ and pre-selection $P_0$, then $\sigma(T)$ is an outcome of BOS on $I'$ with the same limit, budgets and pre-selection $\sigma(P_0)$;
--   3. if the two instances have the same total budget, $B(I')=B(I)$, then for every $\alpha$, whenever $T$ satisfies EJR+ up to $\alpha$ on $I$, the set $\sigma(T)$ satisfies EJR+ up to $\alpha$ on $I'$.
--
--   Each statement holds for every tie-breaking. Together with the corresponding results for the greedy rules and the Method of Equal Shares, this shows that all rules and the proportionality axiom used in the paper are **neutral**: they treat a project only through its supporters and its cost, never through its name. Applying the statement to $\sigma^{-1}$ gives the converse implications.
--
--   **Formalization Note** The relabeling is `σ : P ≃ P` with `I'.approvals i = (I.approvals i).map σ.toEmbedding` and `I'.cost (σ p) = I.cost p`; outcomes are `IsSeqPhragmenOutcome` and `IsBOSOutcome`, and EJR+ is `EJRPlus`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Sequential Phragmén, BOS, EJR+).

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

namespace MixedPB

theorem seq_phragmen_bos_ejr_plus_neutral {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (σ : P ≃ P)
    (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
    (hcost : ∀ p, I'.cost (σ p) = I.cost p) (B : ℝ) (P₀ T : Finset P) :
    (∀ π : Fin n → ℝ, IsSeqPhragmenOutcome I B π P₀ T →
      IsSeqPhragmenOutcome I' B π (P₀.map σ.toEmbedding) (T.map σ.toEmbedding)) ∧
    (∀ b : Fin n → ℝ, IsBOSOutcome I B b P₀ T →
      IsBOSOutcome I' B b (P₀.map σ.toEmbedding) (T.map σ.toEmbedding)) ∧
    (I'.budget = I.budget → ∀ α : ℝ, EJRPlus I α T → EJRPlus I' α (T.map σ.toEmbedding)) := by sorry

end MixedPB
