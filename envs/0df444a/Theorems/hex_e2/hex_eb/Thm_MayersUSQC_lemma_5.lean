-- Prove2me | Theorems.hex_e2.hex_eb.Thm_MayersUSQC_lemma_5
-- name    : MayersUSQC.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:08.018485+00:00
-- url     : https://prove2.me/theorems/e2eb8598-004c-5500-8ccf-7969429c9d7b
-- title:
--   Lemma 5 — the strong small sphere property with $d''\le d_W/2$ makes $\langle\tilde\phi|\tilde\rho_{s,k}|\tilde\phi\rangle$ independent of $k$
-- statement:
--   Let $E$ be a finite set of positions with Alice's bases $a[E]$ and Bob's bases $\tilde b[E]=\bar a[E]$, $F$ an $r\times|E|$ and $K$ an $m\times|E|$ binary matrix, $s\in\{0,1\}^r$, and $\tilde\rho_{s,k}=|C_{s,k}|^{-1}\sum_{\alpha\in C_{s,k}}|\Psi(\alpha,a[E])\rangle\langle\Psi(\alpha,a[E])|$ with $C_{s,k}=\{\alpha\in\{0,1\}^E\mid F\bullet\alpha=s,\ K\bullet\alpha=k\}$. Let $\tilde\phi$ be any vector of the state space of the photons in $E$ with the strong small sphere property of radius $d''$ around $h[E]$ ($\langle\tilde\phi|\Psi(\alpha,\tilde b[E])\rangle=0$ whenever $d(\alpha,h[E])\ge d''$), and $d''\le d_W/2$. Then $\langle\tilde\phi|\tilde\rho_{s,k}|\tilde\phi\rangle=\langle\tilde\phi|\tilde\rho_{s,k'}|\tilde\phi\rangle$ for all keys $k,k'$ (with $\tilde\rho_{s,k}=0$ when $C_{s,k}=\emptyset$; under the hypotheses $C_{s,k}$ is empty for every $k$ or for none).
--
--   Differences from the source:
--   - reading: C_{s,k} is the set of strings α ∈ {0,1}^D … for which F • g[E] = s and K • g[E] = k; ρ̃_{k,s}, C_{k,s} → α ∈ {0,1}^E with F • α = s and K • α = k; ρ̃_{s,k}, C_{s,k} throughout; reason: notation slips: the set is of strings α on E, and both index orders denote the same objects
--   - reading: G* = C^⊥[F, K] − C^⊥[F], "the linear combinations of rows in F and K which contain at least one row in K" (p. 360) → G* = {uF + wK | w ≠ 0}; it equals the set difference when the rows of K are independent modulo those of F and contains 0 otherwise; reason: p. 360 remarks that d_W > 0 implies the rows of K are linearly independent, which holds only under this reading; the proof of Lemma 4 bounds exactly this event. Under the set-difference reading Corollary 1 is false (DISPROOF.md)
--   - encoding: |α⟩ = Ψ(α, b̃[E]) with Bob's bases b̃ → Ψ(α, ā[E]) with ā the conjugate of Alice's bases; reason: on E, a[i] = b[i] and i ∉ R, so b̃[i] is the opposite of a[i] (p. 374)
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Lemma 5, p. 382

import Mathlib
import Definitions.hex_83.hex_4e.Def_MayersUSQC_KeyStates

namespace MayersUSQC

/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Lemma 5 (p. 382): for a key `k ∈ {0,1}^m` and a
syndrome `s ∈ {0,1}^r`, let `ρ̃_{s,k} = |C_{s,k}|^{−1} Σ_{α ∈ C_{s,k}} |Ψ(α, a[E])⟩⟨Ψ(α, a[E])|`,
where `C_{s,k}` is the set of strings `α ∈ {0,1}^E` with `F • α = s` and `K • α = k`. Consider any
state `φ̃` on the state space of the photons in `E`. If `φ̃` has the strong small sphere property
with radius `d″ ≤ d_W/2` (around `h[E]`, in Bob's bases `b̃[E] = ā[E]`), then `⟨φ̃|ρ̃_{s,k}|φ̃⟩` is
independent of `k`: it takes the same value at any two keys `k, k′`. (Under the hypotheses either
`φ̃ = 0`, when `d″ ≤ 0`, or the rows of `K` are independent modulo those of `F`, when `d″ > 0`, so
`C_{s,k}` is empty for every `k` or for none; `ρ̃_{s,k}` with `C_{s,k} = ∅` is the zero matrix.) -/
theorem lemma_5 {ι : Type*} [Fintype ι] [DecidableEq ι] {r m : ℕ}
    (F : Matrix (Fin r) ι (ZMod 2)) (K : Matrix (Fin m) ι (ZMod 2)) (s : Fin r → ZMod 2)
    (a : ι → Bool) (h : ι → ZMod 2) (φ : (ι → ZMod 2) → ℂ) (d : ℝ)
    (hssp : StrongSmallSphere φ (conjBases a) h d) (hdW : dWGe F K (2 * d))
    (k k' : Fin m → ZMod 2) :
    expectation φ (rhoSK F K s k a) = expectation φ (rhoSK F K s k' a) := by sorry

end MayersUSQC
