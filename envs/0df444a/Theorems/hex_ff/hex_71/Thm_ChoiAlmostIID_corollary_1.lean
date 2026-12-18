-- Prove2me | Theorems.hex_ff.hex_71.Thm_ChoiAlmostIID_corollary_1
-- name    : ChoiAlmostIID.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:35.134836+00:00
-- url     : https://prove2.me/theorems/ff719063-40c8-5c61-a986-01baecf2a618
-- title:
--   Corollary 1 (fixed Stinespring representation)
-- statement:
--   Let $\Phi\in\mathrm{CPTP}(A,B)$ and fix an arbitrary minimal Stinespring isometry $V_\Phi\in\mathcal L(A,BE)$ for $\Phi$. If $\mathcal N$ is an $(n\ r)$-Choi-almost-iid channel along $\Phi$ ($n\ge1$, $0\le r\le n$), then the extension channel and the operator decomposition of Proposition 1 may be chosen with this $E$ and this $V_\Phi$: there is an extension channel $\mathcal N_{A^n\to B^nE^n}$ of $\mathcal N$ such that (i) $\mathcal N_{A^n\to B^nE^n}$ is permutation covariant, $\mathcal N_{A^n\to B^nE^n}(U^\pi_{A^n}X(U^\pi_{A^n})^\dagger)=U^\pi_{B^nE^n}\mathcal N_{A^n\to B^nE^n}(X)(U^\pi_{B^nE^n})^\dagger$ for every $\pi\in S_n$ and $X$ (23), $U^\pi_{B^nE^n}$ permuting the composite sites $B_iE_i$; (ii) there are a positive semidefinite unit-trace matrix $\beta=(\beta_{tt'})$ and an orthonormal basis $\{K_t\}$ of $\operatorname{span}\mathcal K(A^n\to B^nE^n,V_\Phi^{\otimes(n-r)})$ with $\sum_{t,t'}\beta_{tt'}K_{t'}^\dagger K_t=1_{A^n}$ (24) and $\mathcal N_{A^n\to B^nE^n}(X)=\sum_{t,t'}\beta_{tt'}K_tXK_{t'}^\dagger$ for all $X$ (25), with every $K_t\in\mathcal K(A^n\to B^nE^n,V_\Phi^{\otimes(n-r)})$. Minimal means $d_E=\operatorname{rank}J(\Phi)$ (the Choi rank, Appendix A).
--
--   Differences from the source:
--   - encoding: finite-dimensional (nonzero) Hilbert spaces A, B, E and their n-fold tensor products → C^a for a finite nonempty index type a; A^n indexed by Fin n -> a; composite sites (BE)^n by Fin n -> b x e; reason: Lean convention; nonzero dimension is presupposed by |Omega>, J(.) and <.,.>_nHS (Section 2), so only undefined cases are excluded
--   - encoding: channels: completely positive trace-preserving linear maps → maps with a finite Choi-Kraus decomposition (the published WildeQIT.QChannel); reason: Choi-Kraus theorem: in finite dimension these are exactly the CPTP maps
--   - encoding: B^nE^n (resp. C^nA prime^n) with the site-wise grouping fixed by the paper → the composite-site system Fin n -> b x e (resp. Fin n -> c x a); Tr_{E^n} sums the e-coordinates; reason: the paper itself identifies (BE)^n with B^nE^n site by site (pp. 6, 9); same instances
--   - reading: minimal Stinespring isometry (not defined in the paper body; Appendix A) → d_E equals the rank of the normalized Choi state J(Phi); reason: the standard notion, used in Appendix A; a Stinespring isometry is minimal exactly when its environment dimension is the Choi rank
--   - reading: the operator decomposition of Proposition 1, with the Moreover choice of basis → the basis is required to lie in K(A^n -> B^nE^n, V_Phi^(n-r)); reason: the decomposition of Proposition 1 includes its Moreover clause; the paper uses this basis through Corollary 1 in Appendix E and Theorem 1
-- source:
--   arXiv:2610.00442v1, Corollary 1, p. 11

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Corollary 1, p. 11 (fixed Stinespring representation): for `Φ ∈ CPTP(A, B)` and an arbitrary
fixed minimal Stinespring isometry `V_Φ ∈ ℒ(A, BE)` (40), every `(n r)`-Choi-almost-iid channel
`𝒩` along `Φ` has an extension channel `𝒩_{A^n → B^nE^n}` with this `E` and the operator
decomposition of Proposition 1 with this `V_Φ`: permutation covariant, `β` PSD of unit trace,
an `⟨·,·⟩_nHS`-orthonormal basis `{K_t}` of `span 𝒦(A^n → B^nE^n, V_Φ^{⊗(n−r)})` with every
`K_t ∈ 𝒦`, and (24), (25). -/
theorem corollary_1 {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ)
    {E : Type} [Fintype E] [DecidableEq E] (VΦ : Matrix (b × E) a ℂ)
    (hV : IsMinimalStinespring Φ VΦ) (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n)
    (N : SupOp (Fin n → a) (Fin n → b)) (hN : IsChoiAlmostIID n r Φ N) :
    ∃ Next : SupOp (Fin n → a) (Fin n → b × E),
      IsCPTP Next ∧ IsChannelExtension Next N ∧ IsPermCovariant Next ∧
      ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (β : Matrix T T ℂ)
        (K : T → Matrix (Fin n → b × E) (Fin n → a) ℂ),
        β.PosSemidef ∧ β.trace = 1 ∧
        IsNHSOrthonormalBasis K (Submodule.span ℂ (opDefectSet n (n - r) VΦ)) ∧
        ∑ t, ∑ t', β t t' • ((K t')ᴴ * K t) = 1 ∧
        (∀ X, Next X = ∑ t, ∑ t', β t t' • (K t * X * (K t')ᴴ)) ∧
        (∀ t, K t ∈ opDefectSet n (n - r) VΦ) := by sorry

end ChoiAlmostIID
