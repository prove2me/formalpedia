-- Prove2me | Theorems.hex_f7.hex_b4.Thm_FermiLindbladLearn_lemma_D_1
-- name    : FermiLindbladLearn.lemma_D_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:29.261453+00:00
-- url     : https://prove2.me/theorems/f7b49662-61ba-568c-ba34-7546ac36d5b2
-- title:
--   Lemma D.1 — ancillary parity operators realize the dressed curves: $d^{-2}\mathrm{tr}[P_{C|D}\Phi^{[m]}_t(Q_D)]=M^\eta_{C,D}(t)$
-- statement:
--   Let $\mathcal L$ be a parity-covariant generator on $m$ modes, $\Phi_t=e^{t\mathcal L}$ and $\Phi^{[m]}_t$ its fermionic extension to $m$ idle ancillary modes (with one Majorana $\xi_j$ on each). For every $C,D$ with $\pi(C)=\pi(D)$, $d^{-2}\mathrm{tr}[P_{C|D}\Phi^{[m]}_t(Q_D)]=M^\eta_{C,D}(t)$ (116), with $Q_D=i^p\Gamma_D\Xi_D$ and $P_{C|D}=i^p\Gamma_C\Xi_D$ (115). If $\pi(C)\ne\pi(D)$, then $M^\eta_{C,D}(t)=0$ by parity covariance.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - generalization: $\Phi_t=e^{t\mathcal L}$ for the unknown generator $\mathcal L\in\mathbb L_k$ → $e^{t\mathcal L}$ for every parity-covariant $\mathcal L$ and every real $t$; reason: the proof uses only parity covariance of $\Phi_t$; every $\mathcal L\in\mathbb L_k$ is parity covariant and $t\ge0$ is included, so the source's statement is a special case
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma D.1, p. 42

import Mathlib
import Definitions.hex_9b.hex_29.Def_FermiLindbladLearn_Shadow

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Lemma D.1 (Ancillary parity operators realize the dressed transfer curves),
arXiv:2610.00448v1, p. 42. Let `L` be a parity-covariant generator on `m` modes,
`Φ_t = e^{tL}` and `Φ^{[m]}_t` its fermionic extension to the `m` idle ancillary modes. For every
`C, D` with `π(C) = π(D)`, `d^{−2} tr[P_{C|D} Φ^{[m]}_t(Q_D)] = M^η_{C,D}(t)` (116), with
`Q_D = i^p Γ_D Ξ_D`, `P_{C|D} = i^p Γ_C Ξ_D` (115); if `π(C) ≠ π(D)` then `M^η_{C,D}(t) = 0`. -/
theorem lemma_D_1 {m : ℕ} (hm : 1 ≤ m) (L : SOp m) (hL : IsParityCov L) (t : ℝ) (C D : Lab m) :
    (par C = par D →
      (((2 : ℂ) ^ m) ^ 2)⁻¹ * (PCD C D * app (ext m (evolution L t)) (QD D)).trace =
        Mcurve L t C D) ∧
    (par C ≠ par D → Mcurve L t C D = 0) := by sorry

end FermiLindbladLearn
