-- Prove2me | Theorems.hex_ff.hex_f4.Thm_BulkSpectralGap_proposition_5_8
-- name    : BulkSpectralGap.proposition_5_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:49:03.217388+00:00
-- url     : https://prove2.me/theorems/fff41056-f6eb-5d85-9b13-d9d86e9b0077
-- title:
--   Proposition 5.8 — OBC-gapless non-halting instances with a bulk-gapped KMS ground state (for every family with the promise (S156))
-- statement:
--   Let $M$ be a machine whose halting set is not computable (e.g. a universal Turing machine), and let $m\mapsto F(m)$ be a computable map to exactly encoded translation-invariant nearest-neighbour systems on $\mathbb Z^2$ ($\Lambda(L)=\{-L,\dots,L\}^2$) with fixed local dimension and uniformly bounded terms, satisfying the promise (S156) of [CPW15] under open boundary conditions: if $M(m)$ halts, $F(m)$ is non-degenerate uniformly gapped with gap at least $1$ (Definition 5.2); if not, $F(m)$ is strongly gapless (Definition 5.5). Fix $\gamma_0\in(0,1)$. Then there is a non-halting input $m'$ and a KMS ground state $\tilde\omega$ of $F(m')$ with a locally non-degenerate bulk spectral gap of at least $\gamma_0$.
--
--   So strong gaplessness under open boundary conditions can coexist with a bulk-gapped KMS ground state.
--
--   Differences from the source:
--   - generalization: the family $\{H^{\Lambda(L)}_{\mathrm{CPW}}(m)\}$ of [CPW15] for its fixed universal Turing machine → every computable, exactly encoded, fixed-dimension, uniformly bounded 2D translation-invariant nearest-neighbour family with the promise (S156), for any machine with non-computable halting set; reason: the proof runs the machine and Algorithm 1 in parallel (Statement (A), p. 47), using only (S156), [BDN16, Proposition 5.4], Theorem 2.5 and exact decidability of each level (Remark 2.3) from local terms computed exactly from $m$; the CPW15 family is computable with algebraic entries, and a universal machine has non-computable halting set
--   - encoding: local interaction matrices with exactly encoded algebraic entries; algorithms; a fixed universal Turing machine $M$ → codes `Inst` (local dimension and, for every entry, an integer polynomial with an isolating rational box), `Computable`/`Partrec` maps on codes, a universal partial recursive code `u` with `Halts u m` for “$M(m)$ halts”; reason: a standard exact encoding; every valid code denotes Hermitian matrices with algebraic entries and every such pair of matrices has a code
--   - encoding: $\|h\|\le C$ → $-C\le h\le C$ (`OpNormLE`); reason: equivalent for Hermitian $h$
--   - encoding: states $\omega$ of the quasi-local algebra $\mathcal A$; conditions for all $a$ in the domain of $\delta_F$ → consistent families of normalized positive linear functionals on the local algebras $\mathcal A_S$; conditions for all $a\in\mathcal A_{\mathrm{loc}}$; reason: a state of $\mathcal A$ is determined by and extends uniquely from its restriction to $\mathcal A_{\mathrm{loc}}$, and $\mathcal A_{\mathrm{loc}}$ is a core for $\delta_F$ (p. 13)
--   - encoding: the GNS representation $(\mathcal H_\omega,\pi_\omega,\Omega_\omega)$ and $H_\omega$ of Proposition 1.4 → every GNS triple of $\omega$, and $H_\omega$ := the closure of $\pi(a)\Omega\mapsto -i\pi(\delta_F(a))\Omega$ on $\pi(\mathcal A_{\mathrm{loc}})\Omega$; reason: GNS triples are unitarily equivalent and the spectral conditions are invariant; for a KMS ground state this closure is the positive self-adjoint operator of Eq. (S10), for which $\pi(\mathcal A_{\mathrm{loc}})\Omega$ is a core
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Proposition 5.8, p. 48 (Section 5.2, Eq. (S156), p. 47)

import Mathlib
import Definitions.hex_45.hex_79.Def_BulkSpectralGap_Instances
import Definitions.hex_46.hex_2c.Def_BulkSpectralGap_FiniteVolume

namespace BulkSpectralGap

/-- **Proposition 5.8** (arXiv:2606.03836v5, p. 48), for every family with the promise (S156)
of [CPW15]. Let `u` be a machine with non-computable halting set (a universal machine) and
`m ↦ F(m)` a computable map to exactly encoded 2D translation-invariant nearest-neighbour
systems on `ℤ²` (`Λ(L) = {−L,…,L}²`) with fixed local dimension and uniformly bounded terms such
that, under open boundary conditions, `F(m)` is non-degenerate uniformly gapped with gap at least
`1` when `u` halts on `m` (Definition 5.2) and strongly gapless when it does not
(Definition 5.5). Then for every `γ₀ ∈ (0, 1)` there is a non-halting input `m'` and a KMS ground
state of `F(m')` with a locally non-degenerate bulk spectral gap of at least `γ₀`. -/
theorem proposition_5_8 (u : Nat.Partrec.Code) (hu : ¬ ComputablePred (Halts u))
    (q : ℕ) (C : ℝ) (F : ℕ → Inst2) (hF : Computable F)
    (hFv : ∀ m, (F m).IsValid ∧ (F m).dim = q ∧ OpNormLE (F m).h₁ C ∧ OpNormLE (F m).hr C ∧
      OpNormLE (F m).hc C)
    (hYes : ∀ m, Halts u m → (F m).dyn.HasUniformGapOBC 1)
    (hNo : ∀ m, ¬ Halts u m → (F m).dyn.IsStronglyGaplessOBC)
    (γ₀ : ℝ) (hγ₀ : γ₀ ∈ Set.Ioo 0 1) :
    ∃ m', ¬ Halts u m' ∧
      ∃ ω, (F m').dyn.IsKMSGroundState ω ∧ HasLocNondegGap (F m').dyn ω γ₀ := by sorry

end BulkSpectralGap
