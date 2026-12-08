-- Prove2me | Theorems.hex_ec.hex_a5.Thm_SmithSmolinAddExt_theorem_3
-- name    : SmithSmolinAddExt.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:44.293337+00:00
-- url     : https://prove2.me/theorems/eca5ccde-53d2-5a32-9a38-c3474824692d
-- title:
--   Theorem 3: $Q(\mathcal N)\le Q^{(1)}(\mathcal T)$ for every additive extension $\mathcal T$, and $C_p(\mathcal N)\le Q^{(1)}(\mathcal T)$ if $\mathcal T$ is degradable
-- statement:
--   Let $\mathcal N:A\to B$ and $\mathcal T:A\to B'$ be finite-dimensional channels, and let $\mathcal T$ be an additive extension of $\mathcal N$ (some channel $\mathcal R$ with $\mathcal N=\mathcal R\circ\mathcal T$, and $Q(\mathcal T)=Q^{(1)}(\mathcal T)$). Then
--   $$Q(\mathcal N)\le Q^{(1)}(\mathcal T),$$
--   and if moreover $\mathcal T$ is degradable,
--   $$C_p(\mathcal N)\le Q^{(1)}(\mathcal T).$$
--
--   Differences from the source:
--   - encoding: Q(N) = lim_n (1/n) max_φ I_c(N^{⊗n}, φ) (Eq. (1)) → Qcap N = sup_{n ≥ 1} (1/n) Q^(1)(N^{⊗n}); reason: Q^(1)(N^{⊗n}) is superadditive (product inputs) and at most n log₂|B|, so by Fekete's lemma the limit exists and equals the supremum; no default value is involved
--   - encoding: C_p(N) = lim_n (1/n) C_p^(1)(N^{⊗n}) (Eq. (3)) → Cp N = sup_{n ≥ 1} (1/n) C_p^(1)(N^{⊗n}), C_p^(1) the supremum of Eq. (4) over finite ensembles of pure states and classical channels Fin m → Fin k, with U the canonical isometric extension; reason: C_p^(1)(N^{⊗n}) is superadditive (product ensembles) and at most n log₂|B|, so by Fekete's lemma the limit exists and equals the supremum
--   - encoding: Q^(1)(N) = max_φ I_c(N, φ), I_c defined through a purification (Eqs. (2), (5)) → Q1 N = supremum over density operators φ of S(N(φ)) − S(N̂(φ)), N̂ the complementary channel of the canonical isometric extension, S in bits; reason: for a purification of φ, S(AB) of the output equals S(N̂(φ)) and S(B) = S(N(φ)) (the paper's own form in Eqs. (17), (34)); any isometric extension gives the same entropies; the maximum is attained by compactness
--   - encoding: quantum channels; N = R ∘ T → Kraus-form WildeQIT.QChannel between finite types; N = R ∘ T as equality of the maps on every operator; reason: every finite-dimensional CPTP map has a Kraus form; linear maps that agree on density operators agree on all operators
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Theorem 3, PDF p. 2

import Mathlib
import Definitions.hex_e0.hex_9a.Def_SmithSmolinAddExt_Extensions

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Theorem 3, PDF p. 2.
-/

namespace SmithSmolinAddExt

open WildeQIT

/-- **Theorem 3** (arXiv:0712.2471v1, PDF p. 2, Eqs. (6)-(7)): "The quantum capacity of a channel
`N` satisfies `Q(N) ≤ Q^(1)(T)` for all additive extensions, `T`, of `N`. Furthermore, if `T` is
degradable, the private classical capacity of `N` satisfies `C_p(N) ≤ Q^(1)(T)`."
Both conclusions, for finite-dimensional channels `N : A → B`, `T : A → B′`. -/
theorem theorem_3 {a b b' : Type} [Fintype a] [Fintype b] [Fintype b'] [DecidableEq a]
    [DecidableEq b] [DecidableEq b'] (N : QChannel a b) (T : QChannel a b')
    (hT : IsAdditiveExtension T N) :
    Qcap N ≤ Q1 T ∧ (WildeQIT.Degradable.IsDegradable T → Cp N ≤ Q1 T) := by sorry

end SmithSmolinAddExt
