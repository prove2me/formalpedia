-- Prove2me | Theorems.hex_e2.hex_05.Thm_ApproxDegradable_proposition_A_5
-- name    : ApproxDegradable.proposition_A_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:48.83453+00:00
-- url     : https://prove2.me/theorems/e205f7cb-65ae-597f-bd85-e2a378b988d3
-- title:
--   Proposition A.5: every $\varepsilon$-close-degradable channel is $(\varepsilon+2\sqrt\varepsilon)$-degradable
-- statement:
--   Let $\Phi:S(A)\to S(B)$ be $\varepsilon$-close-degradable ($\|\Phi-\Psi\|_\diamond\le\varepsilon$ for a degradable $\Psi:S(A)\to S(B)$). Then $\Phi$ is $(\varepsilon+2\sqrt\varepsilon)$-degradable: there is a channel $\Xi:S(B)\to S(E)$ with $\|\Phi^c-\Xi\circ\Phi\|_\diamond\le\varepsilon+2\sqrt\varepsilon$, for the complementary channel $\Phi^c:S(A)\to S(E)$ of the given Stinespring dilation of $\Phi$.
--
--   Differences from the source:
--   - encoding: a channel Φ : S(A) → S(B) with a Stinespring isometry V : A → B ⊗ E, complementary channel Φc(ρ) = tr_B VρV†, |E| = dim E → a Kraus family N : QChannel a b (environment E indexed by N.ι, |E| = card N.ι), Φc = complChannel N (Kraus operators (L_j)_{k,x} = (K_k)_{j,x}); reason: a Kraus family {K_k} is the same datum as the isometry V = Σ_k K_k ⊗ |k⟩_E, and every isometry V : A → B ⊗ E arises this way (K_k = (1 ⊗ ⟨k|)V)
--   - encoding: ‖Θ‖⋄ = max_{ρ ∈ D(A⊗A)} ‖(Θ ⊗ I_A)(ρ)‖tr (unhalved) → WildeQIT.diamondNorm, the supremum over all reference dimensions n and density operators on R_n ⊗ A of the trace norm (unhalved); reason: for a difference of channels a reference of dimension |A| attains the supremum, so the two values coincide; both are unhalved
--   - reading: "Φ is (ε + 2√ε)-degradable" (complement unspecified) → for the complement of the given dilation (every Kraus family N of Φ); reason: strongest reading; ε-degradability does not depend on the dilation, since two complements differ by a channel on the environment and the diamond norm is contractive under channels
--   - encoding: ε ≥ 0 (implicit), √ε → no hypothesis on ε beyond the closeness hypothesis; Real.sqrt; reason: ε ≥ 0 follows from the nonnegativity of the diamond norm, so Real.sqrt ε is the square root
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Proposition A.5, p. 19 (PDF 19)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_37.hex_64.Def_ApproxDegradable_binEnt
import Definitions.hex_fd.hex_e2.Def_ApproxDegradable_Channels
import Definitions.hex_f5.hex_5b.Def_ApproxDegradable_Degradable

open Matrix WildeQIT ZeroCapacityChannels

namespace ApproxDegradable

/-- **Proposition A.5** (Relation between ε-close-degradable and ε-degradable),
arXiv:1412.0980v3, p. 19: every `ε`-close-degradable channel is `(ε + 2√ε)`-degradable (with
respect to the complement of its given Stinespring dilation). -/
theorem proposition_A_5 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) (ε : ℝ) (h : IsEpsCloseDegradable ε N) :
    IsEpsDegradable (ε + 2 * Real.sqrt ε) N := by sorry

end ApproxDegradable
