-- Prove2me | Theorems.hex_e6.hex_02.Thm_WolfBosonicCap_gaussian_optimality_degradable
-- name    : WolfBosonicCap.gaussian_optimality_degradable
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:50.747526+00:00
-- url     : https://prove2.me/theorems/e6021e16-11c0-5bbf-8c9e-9aace0ff787e
-- title:
--   Eq. (11) — Gaussian optimality: $Q(\otimes_iT_i)=\sum_i\sup_{\rho_G}J(\rho_G,T_i)$ for degradable Gaussian channels
-- statement:
--   Let $T_0,\dots,T_{k-1}$ be degradable Gaussian channels, $T_i$ from $N_i$ to $N'_i$ modes. The quantum capacity of the product channel $\bigotimes_iT_i$, used once per use of every $T_i$, is
--   $$Q\Big(\bigotimes_iT_i\Big)=\sum_i\sup_{\rho_G}J(\rho_G,T_i),$$
--   where each supremum is taken over Gaussian input states $\rho_G$ of the modes of $T_i$. Both sides may be $+\infty$.
--
--   Differences from the source:
--   - encoding: N bosonic modes with canonical operators R, density operators and channels on L²(ℝ^N) → Fock-basis arrays on ℓ²(M → ℕ) for a finite mode type M; trace class, density operators and channels (CPTP on trace class, all finite amplifications) from the published Dependency50.P33; W_ξ = e^{iξ·R} as the product of the published Fock displacement matrices (Dependency50.P39); reason: unitarily equivalent model (Hermite functions); no cutoff; the same instances
--   - encoding: Q(T) = lim_n (1/n) sup_ρ J(ρ, T^{⊗n}) (Eq. (7)), possibly +∞ → qCap T = ⨆_{n ≥ 1} (1/n) ⨆_ρ J(ρ, T^{⊗n}) in EReal, T^{⊗n} a chosen channel with T^{⊗n}(⊗ρᵢ) = ⊗T(ρᵢ); reason: a_n = sup_ρ J(ρ, T^{⊗n}) ≥ 0 is superadditive (product inputs), so by Fekete's lemma the limit exists in [0, ∞] and equals sup_n a_n/n; the tensor power is unique on trace class
--   - reading: sup over all input states ρ in Eq. (7) → sup over input density operators with finite second moments (χ_ρ of class C²); reason: the class on which the paper's covariance-matrix arguments operate and the entropies of Gaussian-channel outputs are finite; one domain for every item (planning reading, BRIEF repair of Eq. (11))
--   - encoding: J(ρ, T) = S(T(ρ)) − S((T ⊗ id)(ψ)), ψ a purification (Eq. (8)), log base 2 → cohInfo ρ T = (I(ρ, T) − S(ρ))/ln 2 with the published mutual information I(ρ, T) = D((T⊗id)(ψ) ‖ T(ρ) ⊗ ρ_R) and entropy (Frontier18.P01, nats); reason: equal to the printed difference whenever the entropies are finite (I = S(T(ρ)) + S(ρ) − S((T⊗id)ψ)); finite for every input of finite entropy (I ≤ 2S(ρ)), so no ∞ − ∞ arises
--   - encoding: ⊗ᵢ Tᵢ for a set of channels → tensorCh T, a chosen channel P on the modes Σ i, M i with P(⊗ᵢρᵢ) = ⊗ᵢTᵢ(ρᵢ) for trace-class ρᵢ, for a family indexed by Fin k; reason: product operators span a trace-norm dense set and channels are trace-norm continuous, so P is unique on trace class; it exists for channels; every finite set is such a family
--   - encoding: T degradable: ∃ channel T′ with T′ ∘ T = T_c, T_c the conjugate channel of the (Gaussian) dilation → ∃ a complement T_c of T from some isometry (published Frontier18.P01.Complementary) and a channel T′ with T′ ∘ T = T_c on all states; reason: complements of a channel are related by partial isometries of their environments (Stinespring uniqueness), so degradability does not depend on the dilation
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, Eq. (11), p. 3

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_43.hex_5e.Def_WolfBosonicCap_PhaseSpace
import Definitions.hex_e0.hex_d7.Def_WolfBosonicCap_Moments
import Definitions.hex_d3.hex_a1.Def_WolfBosonicCap_Composite
import Definitions.hex_73.hex_19.Def_WolfBosonicCap_GaussianChannel
import Definitions.hex_75.hex_71.Def_WolfBosonicCap_Capacity
import Definitions.hex_7a.hex_4f.Def_WolfBosonicCap_Degradable
import Definitions.hex_bc.hex_93.Def_WolfBosonicCap_OneWayDistillation
import Definitions.hex_fc.hex_57.Def_WolfBosonicCap_Teleportation

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClass IsTraceClassChannel)

attribute [local instance] Classical.propDecidable

namespace WolfBosonicCap

/-- Eq. (11) (arXiv:quant-ph/0606132v1, p. 3): for degradable Gaussian channels `T₀, …, T_{k−1}`
the quantum capacity of the product channel `⊗ᵢ Tᵢ` is the sum of the single-channel suprema of the
coherent information over Gaussian input states. -/
theorem gaussian_optimality_degradable {k : ℕ} {M M' : Fin k → Type} [∀ i, Fintype (M i)]
    [∀ i, Fintype (M' i)] (T : ∀ i, Op (M i) → Op (M' i)) (hG : ∀ i, IsGaussian (T i))
    (hdeg : ∀ i, IsDegradable (T i)) :
    qCap (tensorCh T) = ∑ i, ⨆ (ρ : Op (M i)) (_ : IsGaussianState ρ), cohInfo ρ (T i) := by sorry

end WolfBosonicCap
