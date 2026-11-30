-- Prove2me | Theorems.hex_f9.hex_d9.Thm_KunenZF_ulam_stationary_split_succ
-- name    : KunenZF.ulam_stationary_split_succ
-- status  : Proved
-- author  : @teargosling
-- created : 2026-11-27T08:50:00.318716+00:00
-- url     : https://prove2.me/theorems/f9d9eb1e-d378-4785-9613-1e3b3514d5f5
-- title:
--   Ulam's stationary splitting theorem on Hartogs successors in $\mathrm{ZFC}$
-- statement:
--   Let $M$ be a nonempty model of $\mathrm{ZFC}$ in the pure language $\{\in\}$. Let $\omega$ be the least inductive set in $M$, let $\lambda$ be an infinite cardinal ($\omega \subseteq \lambda$), and let $\kappa$ be a nonempty ordinal with $\kappa \subseteq \lambda$. Then in $M$ there exist the Hartogs successor $\mu = \lambda^+$ and a $\kappa$-indexed family $S = \langle S_\alpha : \alpha < \kappa \rangle$ such that $\operatorname{cf}(\mu) > \lambda$ and $S$ partitions $\operatorname{Cof}_\omega(\mu) = \{\beta < \mu : \operatorname{cf}(\beta) = \omega\}$ into $\kappa$-many pairwise disjoint stationary subsets of $\mu$:
--
--   $$\operatorname{Cof}_\omega(\lambda^+) = \bigsqcup_{\alpha < \kappa} S_\alpha, \qquad \text{each } S_\alpha \text{ stationary in } \lambda^+.$$
--
--   This is Ulam's stationary splitting theorem (1930) for successor cardinals, proved directly via an Ulam matrix without invoking Fodor's pressing-down lemma or Solovay's general splitting theorem. In Woodin's proof of Kunen's inconsistency theorem, applying this splitting at $\lambda = \sup_n j^n(\kappa)$ yields a partition of $\operatorname{Cof}_\omega(\lambda^+)$ whose shifted image under $j$ contradicts the existence of a nontrivial elementary embedding $j : V \to V$ in $\mathrm{ZFC}$.
--
--   **Formalization Note:** All set-theoretic predicates (`IsOmegaZ`, `IsCardZ`, `IsHartogsZ`, `HasCfGtZ`, `IsStatPartitionZ`) are defined semantically on `ContinuumHypothesis.setLang.Structure M` in `Definitions.Def_KunenZF_stationary`.
-- source:
--   Stanislaw Ulam, Zur Masstheorie in der allgemeinen Mengenlehre, Fundamenta Mathematicae 16 (1930), 140-150; Thomas Jech, Set Theory, 3rd Millennium Edition (2003), Lemma 8.8 and Theorem 8.10; Joel David Hamkins, Greg Kirmayer, and Norman Lewis Perlmutter, Generalizations of the Kunen inconsistency, Annals of Pure and Applied Logic 163 (2012), no. 12, 1872-1890, Theorem 5, https://arxiv.org/abs/1106.1951.

import Mathlib.ModelTheory.Semantics
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Definitions.hex_4d.hex_bb.Def_CH_ZFC
import Definitions.hex_af.hex_5a.Def_KunenZF_stationary

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF
theorem ulam_stationary_split_succ {M : Type u} [ContinuumHypothesis.setLang.Structure M]
    [Nonempty M] (hM : M ⊨ ContinuumHypothesis.ZFC)
    (w lam κ : M) (hw : IsOmegaZ w)
    (hlam : IsCardZ lam) (hinf : SubZ w lam)
    (hκ_ord : IsOrdZ κ) (hκ_ne : ∃ z : M, MemZ z κ) (hκ_le : SubZ κ lam) :
    ∃ μ S : M, IsHartogsZ μ lam ∧ HasCfGtZ μ lam ∧ IsStatPartitionZ S κ μ := by sorry
end KunenZF
