-- Prove2me | Theorems.hex_e2.hex_a2.Thm_ApproxHolevo_lemma_III_2
-- name    : ApproxHolevo.lemma_III_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:40.662019+00:00
-- url     : https://prove2.me/theorems/e2a2bb42-aa7d-5376-bac4-6152e399ac94
-- title:
--   Lemma III.2 (corrected: one-design with $\operatorname{Tr}(\rho)\pi_A$): a qubit channel covariant with a one-design output representation has weakly additive Holevo information and $C=\chi$
-- statement:
--   Let $\mathcal N:A\to B$ be a qubit–qubit channel, $|A|=|B|=2$, covariant with respect to unitary representations $\{(U_A(g),V_B(g))\}_{g\in G}$ of a finite group $G$, where $\{V_B(g)\}$ is a one-design. Then the Holevo information of $\mathcal N$ is weakly additive, $\chi(\mathcal N^{\otimes n})=n\chi(\mathcal N)$ for all $n\in\mathbb N$, and consequently $C(\mathcal N)=\chi(\mathcal N)$.
--
--   Differences from the source:
--   - correction: one-design: (1/|G|) Σ_g U(g)ρU(g)† = π_A for all ρ_A ∈ B(H_A) (p. 6) → (1/|G|) Σ_g U(g)ρU(g)† = Tr(ρ)·π_A for all ρ; reason: the printed identity fails for Tr ρ ≠ 1 (ρ = 0 gives 0 = π_A); both sides of the intended identity are linear in ρ and agree with the printed one on states, which is how the paper uses it (Pauli example p. 7 has the same slip)
--   - reading: a group G (with averages 1/|G|) → a finite group G (Fintype); reason: |G| and finite sums over G appear in the statement and its definitions
--   - encoding: finite-dimensional systems and quantum channels (linear CPTP maps) → matrices indexed by finite types; channels as maps on matrices with a Kraus form; reason: same objects up to a choice of basis; a Kraus form is equivalent to linear CPTP (Choi)
--   - encoding: C(N) = lim_{n→∞} χ(N^{⊗n})/n (Eq. (7)) → capC N = sup_{n ≥ 1} χ(N^{⊗n})/n; reason: χ is superadditive, so by Fekete the limit exists and equals the supremum
--   - encoding: χ(N) = max over ensembles (Eq. (4)) → real sSup over finite ensembles of mixed states; reason: for a channel the set is nonempty, bounded by log|B| and the maximum is attained, so sup = max
--   - encoding: for all n ∈ ℕ → for all n : ℕ, including n = 0; reason: at n = 0 both sides are 0 (one-dimensional output)
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Lemma III.2, p. 7

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_55.hex_82.Def_ApproxHolevo_Entropic
import Definitions.hex_d0.hex_32.Def_ApproxHolevo_Covariance

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Lemma III.2** ([5]), arXiv:1709.01111v3, p. 7. Let `N : A → B` be a qubit–qubit channel
(`|A| = |B| = 2`) covariant with respect to unitary representations `{(U_A(g), V_B(g))}_{g ∈ G}`
of a finite group `G`, where `{V_B(g)}` is a one-design. Then `χ(N^{⊗n}) = nχ(N)` for all `n`,
and consequently `C(N) = χ(N)`. -/
theorem lemma_III_2 {G : Type} [Group G] [Fintype G]
    (U V : G →* Matrix.unitaryGroup (Fin 2) ℂ)
    (N : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) (hN : IsChannel N)
    (hcov : IsCovariant (fun g => (U g : Matrix (Fin 2) (Fin 2) ℂ))
      (fun g => (V g : Matrix (Fin 2) (Fin 2) ℂ)) N)
    (h1 : IsOneDesign (fun g => (V g : Matrix (Fin 2) (Fin 2) ℂ))) :
    (∀ n : ℕ, chi (chanPow n N) = n * chi N) ∧ capC N = chi N := by sorry

end ApproxHolevo
