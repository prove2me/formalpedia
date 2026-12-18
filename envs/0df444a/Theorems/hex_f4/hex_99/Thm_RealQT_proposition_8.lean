-- Prove2me | Theorems.hex_f4.hex_99.Thm_RealQT_proposition_8
-- name    : RealQT.proposition_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:50.037164+00:00
-- url     : https://prove2.me/theorems/f499234e-00dc-5061-b6db-e981675c3040
-- title:
--   Proposition 8 — multilocal QT models embed in multilocal RQT models
-- statement:
--   Let $n\ge1$ parties have complex spaces $\mathbb C^{d_i}$, let $\mathcal S$ partition the parties into $p$ operationally independent sources and $\mathcal M=\{M_1,\dots,M_m\}$ partition them into measurement groups. There are maps depending only on $(d_i)$, $\mathcal S$ and $\mathcal M$: an injective real-linear map $M$ from operators on $\bigotimes_i\mathbb C^{d_i}$ to operators on $\bigotimes_i\mathbb R^{2d_i}$ and injective real-linear maps $E_{M_t}$ on each measurement group, such that
--
--   1. $M$ sends QT states to RQT states, and states that are QT-operationally independent with respect to $\mathcal S$ to RQT-operationally independent states;
--   2. each $E_{M_t}$ sends QT POVMs on $M_t$ to RQT POVMs, so that $E=E_{M_1}\otimes_K\cdots\otimes_KE_{M_m}$ respects the locality $\mathcal M$;
--   3. all inner products between states and effects are preserved:
--   $$\operatorname{Re}\operatorname{tr}[\rho(F_1\otimes_K\cdots\otimes_KF_m)]=\operatorname{tr}\big[M(\rho)\,(E_{M_1}(F_1)\otimes_K\cdots\otimes_KE_{M_m}(F_m))\big]$$
--   for every QT state $\rho$ and QT effects $F_t$ on the groups.
--
--   Differences from the source:
--   - reading: $\mathcal M$ a set of subsets with $\bigcup_iM_i=N$ → a partition (disjoint groups); reason: needed for $E=\bigotimes_KE_{M_i}$ to act on $\bigotimes_i\mathbb C^{d_i}$
--   - reading: $E_{AB\dots}=E_{M_1}\otimes_K\cdots$ injective; inner products between any states and effects → each $E_{M_t}$ injective; the Born rule identity for product effects $F_1\otimes_K\cdots\otimes_KF_m$; reason: real-linear maps of complex matrices do not tensor over $\mathbb C$, so $E$ is evaluated on product effects as in the source's locality
--   - reading: '$2^n$-th the matrix size' → real dimension $\prod_i2d_i$; reason: $2^n$ times the complex dimension
--   - encoding: partitions of the parties into sources / measurement groups → labellings $b:\{1..n\}\to\{1..p\}$ onto (nonempty blocks), operators on blocks indexed by the subsystems of the block; reason: the factor order (the source's $\cong$ and permutations $\Pi$) is explicit in the indexing
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 18 (PDF p. 18), Proposition 8

import Mathlib
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Proposition 8** (multilocal QT models are sub-models of multilocal RQT models, p. 18). For `n ≥ 1`
parties with complex spaces `ℂ^{dᵢ}`, a partition `S` of the parties into `p` operationally independent
sources and a partition `M = {M₁, …, M_m}` of the parties into measurement groups, there are maps,
depending only on `(dᵢ), S, M`: an injective real-linear `M_{AB…}` from operators on `⊗ᵢ ℂ^{dᵢ}` to
operators on `⊗ᵢ ℝ^{2dᵢ}` and injective real-linear `E_{M_t}` on each measurement group, such that
`M_{AB…}` sends QT states to RQT states and QT-operationally independent states (w.r.t. `S`) to
RQT-operationally independent states; each `E_{M_t}` sends QT POVMs to RQT POVMs, so that
`E_{AB…} = E_{M₁} ⊗_K ⋯ ⊗_K E_{M_m}` respects the locality `M`; and all inner products between states
and effects are preserved: `Re tr[ρ (F₁ ⊗_K ⋯ ⊗_K F_m)] = tr[M(ρ) (E_{M₁}(F₁) ⊗_K ⋯ ⊗_K E_{M_m}(F_m))]`. -/
theorem proposition_8 (n : ℕ) (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (p m : ℕ) (bS : Fin n → Fin p) (hbS : Function.Surjective bS)
    (bM : Fin n → Fin m) (hbM : Function.Surjective bM) :
    ∃ (M : Matrix (∀ i, κ i) (∀ i, κ i) ℂ →ₗ[ℝ] Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ)
      (E : ∀ t, Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ →ₗ[ℝ]
        Matrix (BlockSpace (fun i => Fin 2 × κ i) bM t) (BlockSpace (fun i => Fin 2 × κ i) bM t) ℝ),
      Function.Injective M ∧
      (∀ ρ, IsDensity ρ → IsDensity (M ρ)) ∧
      (∀ ρ, IsDensity ρ → IsOpIndep bS ρ → IsOpIndep bS (M ρ)) ∧
      (∀ t, Function.Injective (E t)) ∧
      (∀ t (α : Type) [Fintype α] (F : α → Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ),
        IsPOVM F → IsPOVM (fun x => E t (F x))) ∧
      ∀ (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ)
        (F : ∀ t, Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ),
        IsDensity ρ → (∀ t, IsEffect (F t)) →
        (ρ * blockKron bM F).trace.re = (M ρ * blockKron bM (fun t => E t (F t))).trace := by sorry

end RealQT
