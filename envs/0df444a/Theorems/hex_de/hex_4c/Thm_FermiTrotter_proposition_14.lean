-- Prove2me | Theorems.hex_de.hex_4c.Thm_FermiTrotter_proposition_14
-- name    : FermiTrotter.proposition_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:56.583577+00:00
-- url     : https://prove2.me/theorems/de4c58e0-9929-5ce3-a6d4-4897d3a8ca2b
-- title:
--   Proposition 14 — expectation $|\langle[V,\dots[V,T]]\rangle|=2^p\eta^p+O(\eta^{p-1})$ in the states (149)
-- statement:
--   Let $T,V$ be as in (139) and $|\psi_\eta\rangle,|\phi_\eta\rangle$ as in (149). For every $p\ge1$ there is a constant $C$, depending only on $p$, with the following property. For every even $n=2m\ge2$ and every $1\le\eta\le n/2$, let $X=[V,\dots[V,T]]$ with $p$ copies of $V$. Then the expectation $|\langle\psi_\eta|X|\psi_\eta\rangle|$ ($p$ odd), resp. $|\langle\phi_\eta|X|\phi_\eta\rangle|$ ($p$ even), differs from $2^p\eta^p$ by at most $C\eta^{p-1}$ (Eq. (150)).
--
--   Differences from the source:
--   - reading: = 2^pη^p + O(η^{p−1}) → |value − 2^pη^p| ≤ C η^{p−1} with C depending only on p, uniform in even n and 1 ≤ η ≤ n/2; reason: O(·) hides a constant depending only on p
--   - reading: n (Section 5: n even) → n = 2m with 1 ≤ η ≤ m; reason: (139), (149) use n/2; the paper restricts to even n here
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 14 (p. 35)

import Mathlib
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic
import Definitions.hex_34.hex_eb.Def_FermiTrotter_Tightness

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Proposition 14** (p. 35; proof in Appendix D). Let `T`, `V` be as in (139) and
`|ψ_η⟩`, `|φ_η⟩` as in (149). For every `p ≥ 1` there is `C` (depending only on `p`) such
that for every even `n = 2m ≥ 2` and every `1 ≤ η ≤ n/2`,
`|⟨ψ_η|[V, … [V, T]]|ψ_η⟩|` (`p` odd), resp. `|⟨φ_η|[V, … [V, T]]|φ_η⟩|` (`p` even), with `p`
copies of `V`, equals `2^p η^p + O(η^{p−1})` (Eq. (150)): it differs from `2^p η^p` by at most
`C η^{p−1}`. -/
theorem proposition_14 (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ m η : ℕ, 1 ≤ η → η ≤ m →
      |‖⟪(if Odd p then psiEta (2 * m) η else phiEta (2 * m) η),
          act (adIter (interaction (nuBlock (2 * m))) p (kinetic (tauOnes (2 * m))))
            (if Odd p then psiEta (2 * m) η else phiEta (2 * m) η)⟫_ℂ‖ -
        (2 : ℝ) ^ p * (η : ℝ) ^ p| ≤ C * (η : ℝ) ^ (p - 1) := by sorry

end FermiTrotter
