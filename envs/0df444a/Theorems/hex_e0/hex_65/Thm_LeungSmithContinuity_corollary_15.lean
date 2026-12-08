-- Prove2me | Theorems.hex_e0.hex_65.Thm_LeungSmithContinuity_corollary_15
-- name    : LeungSmithContinuity.corollary_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:11.209319+00:00
-- url     : https://prove2.me/theorems/e065eef8-9c45-58e2-aeb6-f90637d1a22e
-- title:
--   Corollary 15: the private capacity is continuous; $|C_p(\mathcal N)-C_p(\mathcal M)|\le16\epsilon\log d_B+8H(\epsilon)$
-- statement:
--   Let $A'$, $B$ be finite-dimensional systems, $d_B=\dim B$, and let $C_p$ be the operational private classical capacity (Definition 7: the supremum of the privately achievable rates). Then:
--
--   1. $C_p$ is continuous on the set of channels $A'\to B$ with respect to the diamond norm: for every channel $\mathcal N$ and every $\eta>0$ there is $\delta>0$ such that $|C_p(\mathcal N)-C_p(\mathcal M)|<\eta$ for every channel $\mathcal M$ with $\|\mathcal N-\mathcal M\|_\diamond<\delta$.
--   2. For all channels $\mathcal N,\mathcal M:A'\to B$ and every $0\le\epsilon\le1$ with $\|\mathcal N-\mathcal M\|_\diamond\le\epsilon$,
--   $$|C_p(\mathcal N)-C_p(\mathcal M)|\le16\epsilon\log d_B+8H(\epsilon)\qquad\text{(Eq. (34))}.$$
--
--   Here $\log$ is base 2 and $H$ is the binary entropy.
--
--   Differences from the source:
--   - reading: $\|\mathcal N-\mathcal M\|_\diamond\le\epsilon$ with $H(\epsilon)$ the binary entropy, range of $\epsilon$ not stated → $0\le\epsilon\le1$; reason: $H(\epsilon)$ is the binary entropy of a probability and is defined only on $[0,1]$; the bound is stated for every $\epsilon$ in that domain
--   - encoding: Eq. (2): maximum over operators $X$ on $H_{in}\otimes H_{ref}$ with $\|X\|_1=1$ → published `WildeQIT.diamondNorm`: supremum over every finite reference dimension and every density operator of the full trace norm of the output difference; reason: for a difference of channels the maximum is attained on a pure state (as the paper remarks after Eq. (2)), so the values coincide
--   - encoding: "the capacity … is continuous" → $\forall\mathcal N\,\forall\eta>0\,\exists\delta>0\,\forall\mathcal M,\ \|\mathcal N-\mathcal M\|_\diamond<\delta\Rightarrow|F(\mathcal N)-F(\mathcal M)|<\eta$; reason: continuity with respect to the diamond-norm distance on the channels $A^\prime\to B$, the metric the paper uses
--   - encoding: channels are linear trace-preserving completely positive maps → Kraus representations `WildeQIT.QChannel`; reason: Choi–Kraus theorem: the same set of maps
--   - encoding: decoding operation $D_n:B^n\to\{|k\rangle\langle k|\}_{k=1}^{K_n}$; code $\{\rho_k\}_{k=1}^{K_n}$ → a channel $B^{\otimes n}\to\mathbb C^{K}$ all of whose outputs are diagonal; $K\ge1$; reason: a channel into the span of the $|k\rangle\langle k|$ is a measurement; the empty code achieves no rate that a one-word code does not
--   - encoding: $\hat{\mathcal N}(\rho)=\mathrm{Tr}_BU\rho U^\dagger$ for an isometric extension $U$ → the complementary channel of the Kraus-built extension $U=\sum_iK_i\otimes|i\rangle_E$; reason: isometric extensions differ by an isometry on $E$, which does not change the set of privately achievable rates
--   - encoding: finite-dimensional input system $A^\prime$ → finite nonempty index type for $A^\prime$; reason: excludes only the zero-dimensional input, which is not a quantum system
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Corollary 15, p. 7

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_a5.hex_e4.Def_LeungSmithContinuity_Capacities

namespace LeungSmithContinuity

/-- **Corollary 15** (arXiv:0810.4931v2, Sec. IV, p. 7). The private classical capacity of a quantum channel with
finite-dimensional output is continuous. Quantitatively, if `N, M : A' → B` where the dimension of
`B` is `d_B` and `‖N − M‖_⋄ ≤ ε`, then the capacities differ by at most
`16ε log d_B + 8H(ε)` (Eq. (34)).

Formalization note: two clauses, (i) continuity of the capacity at every channel in the
diamond-norm distance and (ii) the explicit bound for every `ε ∈ [0, 1]` (the domain of the binary
entropy `H`, in bits). The capacity is the operational one (supremum of achievable rates), not a
regularized formula. Systems are finite-dimensional (standing assumption of the paper outside
Sec. V); `A'` is nonempty. -/
theorem corollary_15 {A' B : Type} [Fintype A'] [DecidableEq A'] [Nonempty A'] [Fintype B]
    [DecidableEq B] :
    (∀ N : WildeQIT.QChannel A' B, ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ M : WildeQIT.QChannel A' B, WildeQIT.diamondNorm N M < δ →
        |privateCapacity N - privateCapacity M| < η) ∧
    (∀ (N M : WildeQIT.QChannel A' B) (ε : ℝ), 0 ≤ ε → ε ≤ 1 → WildeQIT.diamondNorm N M ≤ ε →
      |privateCapacity N - privateCapacity M| ≤
        16 * ε * Real.logb 2 (Fintype.card B) + 8 * WildeQIT.binaryEntropy ε) := by sorry

end LeungSmithContinuity
