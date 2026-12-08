-- Prove2me | Theorems.hex_ed.hex_46.Thm_QCapStrongConverse_lemma_15
-- name    : QCapStrongConverse.lemma_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:11:31.100198+00:00
-- url     : https://prove2.me/theorems/ed464c25-8594-5f1e-b4e7-4f826dac18d0
-- title:
--   Lemma 15 — change of measure: $E_{sc,eg}(r,\mathcal N)\le D(\tau\|\omega)+\max\{r+H(R|B)_\tau,0\}$
-- statement:
--   Fix $R\simeq A$. Let $\omega_{RB}$ be obtainable from one use of $\mathcal N$ followed by a local channel on $B$: $\omega=(\mathrm{id}_R\otimes\mathcal L\circ\mathcal N)(\psi_{RA})$ for a state $\psi_{RA}$ and a channel $\mathcal L:B\to B'$. For every $r>0$ and every state $\tau_{RB'}$ with $\mathrm{supp}\,\tau\subseteq\mathrm{supp}\,\omega$,
--   $$E_{sc,eg}(r,\mathcal N)\le D(\tau\|\omega)+\max\{r+H(R|B')_\tau,0\},\qquad(C4)$$
--   where $D(\tau\|\omega)=\mathrm{Tr}[\tau(\log\tau-\log\omega)]$.
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - encoding: the bound $E_{sc,eg}(r,\mathcal N)\le X$ for the limit (22) → the sequence $-\frac1n\log F^\star_{eg}(n,r)$ converges to some $E$ with $E\le X$; reason: $E_{sc,eg}$ is defined as this limit, whose existence (Eqs. (22)-(23)) the paper establishes before using it; stating the existence with the bound avoids a junk value
--   - encoding: $D(\tau\|\omega)=\mathrm{Tr}[\tau(\log\tau-\log\omega)]$, $+\infty$ off support → `relEnt τ ω` (real, logarithms on the support) together with the hypothesis $\mathrm{supp}\,\tau\subseteq\mathrm{supp}\,\omega$; reason: the paper only evaluates $D(\tau\|\omega)$ under this support condition, where the two agree
--   - encoding: a decoder / local channel (CPTP map) → `KrausChannel X Y`: finitely many Kraus operators with $\sum_j K_j^\dagger K_j=1$, acting as $\sum_j (1_R\otimes K_j)\rho(1_R\otimes K_j)^\dagger$ on a reference; reason: every finite-dimensional CPTP map has such a Kraus form
--   - reading: 'obtainable from one use of $\mathcal N$ followed by a local channel on $B$', $R\simeq A$ → $\omega=(\mathrm{id}_R\otimes\mathcal L\circ\mathcal N)(\psi_{RA})$ with $R=A$, $\psi$ any density operator on $R\otimes A$ and $\mathcal L:B\to B'$ any channel to any finite system $B'$; reason: the lemma does not restrict the preparation or the output of the local channel; Proposition 18 uses pure $\psi$ and $B'=B^m$
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Lemma 15, p. 23, Eq. (C4)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels
import Definitions.hex_5d.hex_d2.Def_QCapStrongConverse_Codes

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Lemma 15 (Change of measure for entanglement generation).** arXiv:2609.08998v1, Lemma 15,
p. 23, Eq. (C4). Fix `R ≃ A` (here `R = A`). Let `ω_RB′ = (id_R ⊗ ℒ ∘ 𝒩)(ψ_RA)` be obtainable from
one use of `𝒩` followed by a local channel `ℒ : B → B′`. For every `r > 0` and every state `τ_RB′`
with `supp τ ⊆ supp ω`, `E_sc,eg(r, 𝒩) ≤ D(τ‖ω) + max{r + H(R|B′)_τ, 0}`, where
`D(τ‖ω) = Tr[τ(log τ − log ω)]` and `E_sc,eg` is the limit (22). -/
theorem lemma_15 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {B' : Type*} [Fintype B'] [DecidableEq B']
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U)
    (ψ : Matrix (A × A) (A × A) ℂ) (hψ : IsDensity ψ) (L : KrausChannel B B')
    (τ : Matrix (A × B') (A × B') ℂ) (hτ : IsDensity τ)
    (hsupp : supp τ ≤ supp (L.applyRight (chanRef U ψ))) (r : ℝ) (hr : 0 < r) :
    ∃ Esc : ℝ, Tendsto (egExpSeq U r) atTop (𝓝 Esc) ∧
      Esc ≤ relEnt τ (L.applyRight (chanRef U ψ)) + max (r + condEntropy τ) 0 := by sorry

end QCapStrongConverse
