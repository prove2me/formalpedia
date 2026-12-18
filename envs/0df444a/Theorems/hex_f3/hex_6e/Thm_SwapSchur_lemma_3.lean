-- Prove2me | Theorems.hex_f3.hex_6e.Thm_SwapSchur_lemma_3
-- name    : SwapSchur.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:48.752586+00:00
-- url     : https://prove2.me/theorems/f36ed5b8-d3a8-5cb7-8fb4-7cd64cd30a49
-- title:
--   Lemma 3: the column projections send the twirled representative state to a positive multiple of |ϕ_λ⟩⟨ϕ_λ|; no antisymmetric block of more than λ′_1 qudits arises from the λ-isotypic component
-- statement:
--   Let $\lambda\vdash n$ (at most $d$ rows) with columns $S_1,\dots,S_r$ (consecutive blocks), $|\phi_\lambda\rangle=\bigotimes_i|\Lambda_{S_i}\rangle$ and $M=\Pi^-_{S_r}\cdots\Pi^-_{S_1}$. Then
--
--   1. $M\mathcal T(|\phi_\lambda\rangle\langle\phi_\lambda|)M^\dagger=c\,|\phi_\lambda\rangle\langle\phi_\lambda|$ for some $c>0$ (Eq. (A20));
--   2. the column measurements project the twirled representative state onto $|\phi_\lambda\rangle$ with nonzero probability: $\mathrm{tr}(M\mathcal T(|\phi_\lambda\rangle\langle\phi_\lambda|)M^\dagger)>0$;
--   3. no antisymmetric subsystem of more than $\lambda'_1$ qudits can be prepared from the $\lambda$-isotypic component by SU($d$)-invariant operations: $\Pi^-_SX\sigma X^\dagger\Pi^-_S=0$ for every SU($d$)-invariant $X$, every positive semidefinite $\sigma$ supported on the $\lambda$-isotypic component and every set $S$ of more than $\lambda'_1$ qudits.
--
--   Differences from the source:
--   - reading: "∝" in (A20) → = c · |ϕ_λ⟩⟨ϕ_λ| with c > 0; reason: the proof shows the left side is nonzero (identity term of the twirl)
--   - reading: "no antisymmetric subsystem containing more than λ′_1 qudits can be prepared from the λ-isotypic component using SU(d)-invariant operations" → clause 3: Π⁻_S X σ X† Π⁻_S = 0 for every SU(d)-invariant X, every PSD σ with Π_λσΠ_λ = σ and every S with |S| > λ′_1; reason: the printed scope is the whole isotypic component; the proof treats the twirled representative state, and the general claim also follows from Pieri's rule (Lemma 2 asserts it too)
--   - encoding: states of the λ-isotypic component → positive semidefinite σ with Π_λσΠ_λ = σ (no trace normalization); reason: the conclusion is homogeneous in σ
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Lemma 3, p. 23

import Mathlib
import Definitions.hex_e2.hex_86.Def_SwapSchur_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Lemma 3**, arXiv:2610.02103v1, pp. 23-24. Let `λ ⊢ n` (at most `d` rows), `|ϕ_λ⟩` its
representative state (columns as consecutive blocks `S_1, …, S_r`) and
`M = Π⁻_{S_r} ⋯ Π⁻_{S_1}`. Then
(i) `M T(|ϕ_λ⟩⟨ϕ_λ|) M† = c |ϕ_λ⟩⟨ϕ_λ|` for some `c > 0` (Eq. (A20));
(ii) the column measurements project the twirled representative state onto `|ϕ_λ⟩` with nonzero
probability, `Re tr(M T(|ϕ_λ⟩⟨ϕ_λ|) M†) > 0`;
(iii) no antisymmetric subsystem of more than `λ'_1` qudits can be prepared from the `λ`-isotypic
component by SU(d)-invariant operations: for every SU(d)-invariant `X`, every positive
semidefinite `σ` supported on the `λ`-isotypic component and every set `S` of more than `λ'_1`
qudits, `Π⁻_S X σ X† Π⁻_S = 0`. -/
theorem lemma_3 {n d : ℕ} (lam : Partition d n) :
    let φ : Vec n d := repState n d lam.val
    let Mc : Op n d := colProj n d lam.val
    (∃ c : ℝ, 0 < c ∧ Mc * twirl (proj φ) * Mcᴴ = (c : ℂ) • proj φ) ∧
    0 < (Mc * twirl (proj φ) * Mcᴴ).trace.re ∧
    (∀ X : Op n d, IsSUInvariant X → ∀ σ : Op n d, σ.PosSemidef →
      isotypicProjector lam * σ * isotypicProjector lam = σ →
      ∀ S : Finset (Fin n), lam.val.colLen 0 < S.card →
        antisymOn d S * (X * σ * Xᴴ) * antisymOn d S = 0) := by sorry

end SwapSchur
