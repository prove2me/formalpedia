-- Prove2me | Theorems.hex_fb.hex_db.Thm_AmortizedEnt_eqs_7_9_7_10
-- name    : AmortizedEnt.eqs_7_9_7_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:07.584532+00:00
-- url     : https://prove2.me/theorems/fbdbb1d0-e90e-53e8-ab8b-3ddc957cf246
-- title:
--   Eqs. (7.9)–(7.10) — $V(\omega)\le V(\nu^{\otimes n})$ and $\frac1nV(\omega)\le V(\nu)$ for $\nu$-freely-simulable channels (corrected: closure of free channels stated)
-- statement:
--   In a resource theory whose free channels are closed under composition and under tensoring with an identity channel, and contain every relabeling of a system, let $V$ be a resourcefulness measure and $\mathcal N$ a $\nu$-freely-simulable channel. Every protocol that accesses $\mathcal N$ a total of $n\ge1$ times with free channels in between produces a final state $\omega$ with
--   $$V(\omega)\le V(\nu^{\otimes n});$$
--   if moreover $V(\tau\otimes\tau')\le V(\tau)+V(\tau')$ for all states, then $\frac1nV(\omega)\le V(\nu)$, stated as $V(\omega)\le n\,V(\nu)$.
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - correction: "by employing property 1 above and inspecting Figure 5, it is immediate" (no closure property of free channels stated) → premises: free channels closed under composition (hcomp) and under id_C ⊗ · (hext), relabelings of systems free (hrel); reason: the reduction of Figure 5 rewrites the protocol as one free channel acting on ν^{⊗n}, which requires these closure properties; without them (7.9) and (7.10) fail (counterexample in DISPROOF.md: free channels F_1, F, id only, V constant on each system, gives V(ω) = 1 > 0 = V(ν^{⊗1}) = V(ν)); excluded: theories whose free channels are not closed under sequential or parallel composition with identities
--   - encoding: (1/n) V(ω) ≤ V(ν) → V(ω) ≤ n · V(ν) in EReal; reason: equivalent for n ≥ 1, also for infinite values
--   - encoding: V real-valued or +∞ → EReal values; reason: Lean convention
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Eqs. (7.9)-(7.10) (Section 7), freely-simulable bound, p. 25 (PDF p. 25)

import Mathlib
import Definitions.hex_b6.hex_57.Def_AmortizedEnt_ResourceTheory

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Eqs. (7.9)–(7.10)** (arXiv:1707.07721v3, Section 7, p. 25). In a resource theory whose free
channels are closed under composition, under tensoring with an identity channel and contain the
relabelings of systems (disclosed premises: the paper's "inspecting Figure 5"), let `V` be a
resourcefulness measure and `N` a `ν`-freely-simulable channel. Every protocol accessing `N` a
total of `n ≥ 1` times with free channels in between has final state `ω` with
`V(ω) ≤ V(ν^{⊗n})` (7.9); if moreover `V` is subadditive with respect to states,
`(1/n) V(ω) ≤ V(ν)` (7.10), stated as `V(ω) ≤ n V(ν)`. -/
theorem eqs_7_9_7_10 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    (T : ResourceTheory) (V : StateFun) (hV : IsResourceMeasure T V)
    (hcomp : ∀ {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      [Fintype c] [DecidableEq c] (F : Matrix a a ℂ → Matrix b b ℂ)
      (F' : Matrix b b ℂ → Matrix c c ℂ), T.IsFreeChannel F → T.IsFreeChannel F' →
      T.IsFreeChannel (F' ∘ F))
    (hext : ∀ {c a b : Type} [Fintype c] [DecidableEq c] [Fintype a] [DecidableEq a]
      [Fintype b] [DecidableEq b] (F : Matrix a a ℂ → Matrix b b ℂ), T.IsFreeChannel F →
      T.IsFreeChannel (idTensorMap (c := c) F))
    (hrel : ∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (e : a ≃ b), T.IsFreeChannel (fun X : Matrix a a ℂ => Matrix.reindex e e X))
    {C : Type} [Fintype C] [DecidableEq C] (N : WildeQIT.QChannel A B) (ν : Matrix C C ℂ)
    (hsim : IsFreelySimulable T N ν) (n : ℕ) (hn : 1 ≤ n) {Ω : Type} [Fintype Ω]
    [DecidableEq Ω] (P : ResourceProtocol T N n Ω) :
    V.val P.finalState ≤ V.val (tensorPower ν n) ∧
    ((∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
        (τ : Matrix a a ℂ) (τ' : Matrix b b ℂ), WildeQIT.IsDensityOperator τ →
        WildeQIT.IsDensityOperator τ' → V.val (τ ⊗ₖ τ') ≤ V.val τ + V.val τ') →
      V.val P.finalState ≤ (n : EReal) * V.val ν) := by sorry

end AmortizedEnt
