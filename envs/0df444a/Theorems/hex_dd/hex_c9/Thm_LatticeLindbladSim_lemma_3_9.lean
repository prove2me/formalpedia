-- Prove2me | Theorems.hex_dd.hex_c9.Thm_LatticeLindbladSim_lemma_3_9
-- name    : LatticeLindbladSim.lemma_3_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:05.333686+00:00
-- url     : https://prove2.me/theorems/ddc9ab5c-7ff9-5e6f-bf4c-3aacc5bef6a2
-- title:
--   Lemma 3.9 — collision-model approximation of an M-stage dilated evolution: ‖E − Ê‖_◇ ≤ C M⁴ N t_max δ when 4M²δ ≤ 1
-- statement:
--   There is a numerical constant $C>0$ such that for every $d$, every Lindbladian obeying Eqs. (1)–(2) on $N$ sites, every $\delta>0$ and every $M$-stage unitary (Eq. (41), $M\ge1$, $t_i=n_i\delta$, $s_i=m_i\delta$) with $4M^2\delta\le1$, the vacuum-traced channel $\mathcal E$ (Eq. (42)) and the collision-model channel $\hat{\mathcal E}$ (Eqs. (47)–(51): one ancilla qubit $\sigma_{\alpha,e}[j]$ per jump and bin, shared by all stages visiting bin $j$; forward bins by Eq. (48), backward bins by Eq. (49)) satisfy $\|\mathcal E-\hat{\mathcal E}\|_\diamond\le CM^4Nt_{max}\delta$, $t_{max}=\max_{i,j}|t_i-s_j|$.
--
--   Differences from the source:
--   - reading: ∏_α e^{−i√δ(σ†_{α,e}[j]L_{α,e} + h.c.)} in Eqs. (48)–(49), order unspecified → the jump factors of an edge multiplied in increasing α from left to right; reason: the paper fixes no order; the Lean statement fixes one, as the planner's brief allows
--   - encoding: one ancilla qubit per (α, e) and every bin j ∈ ℤ → ancillas only for the bins visited by some stage (Stages.bins); reason: the other ancillas never interact and are traced out
--   - encoding: bosonic Fock spaces Fock(L²(ℝ)) per jump, vacuum, and U_A(t,s) = T exp(−i∫_s^t H_A(τ)dτ) with the symmetric δ of Eq. (6) → any Hilbert space F with exponential vectors e : L²(ℝ)^{fields} → F (⟨e f, e g⟩ = exp⟨f,g⟩, dense span; vacuum e 0) and any family U satisfying the weak Hudson–Parthasarathy QSDE dU = (−iH_A − ½ΣL†L)U dτ − iΣ(L dA† + L† dA)U on exponential vectors for s ≤ t, with U(t,s) = U(s,t)† for t < s (IsFockRealization, IsHPFamily); reason: the exponential vectors determine the Fock space up to unitary equivalence, the weak QSDE has a unique solution (linear integral equation for the matrix elements between total vectors) which exists by [HP84], and the symmetric-δ convention of Eq. (6) is exactly the Itô correction −½ΣL†L; so the quantification is over one object
--   - encoding: diamond norm ‖S‖_◇ (sup over all reference dimensions) → platform RandomDimReduction.Channel.diamond: sup_{‖Y‖₁ ≤ 1} ‖(id ⊗ S)(Y)‖₁ with reference dimension equal to the input dimension, unhalved, valued in ℝ≥0∞; reason: for linear maps a reference of the input dimension attains the supremum, so the value is the same; ℝ≥0∞ avoids a junk real supremum
--   - encoding: N qudits on sites 1..N, edges (x, x+1) → N = n + 1 sites Fin (n+1) (0-based), edges Fin n, edge x joining sites x and x + 1; reason: indexing only; N ≥ 1 is built in
--   - encoding: at most d⁴ − 1 jump operators per edge → exactly d⁴ − 1 jump operators per edge (LindbladData.L e : Fin (d⁴−1) → Op), unused ones zero; reason: zero jump operators contribute nothing to 𝓛 or to the dilation; every family of at most d⁴−1 jumps is padded
-- source:
--   arXiv:2609.36203v1, Lemma 3.9, p. 15

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision

set_option autoImplicit false

open scoped ENNReal

namespace LatticeLindbladSim

/-- **Lemma 3.9** (arXiv:2609.36203v1, p. 15). There is a numerical constant `C > 0` such that
for every local dimension `d`, every chain of `N = n + 1` sites, every Lindbladian obeying
Eqs. (1)–(2) and every `M`-stage unitary (Eq. (41)) with `t_i = n_i δ`, `s_i = m_i δ` and
`4M²δ ≤ 1`, the vacuum-traced channel `E` (Eq. (42)) and the collision-model channel `Ê`
(Eqs. (47)–(51)) satisfy `‖E − Ê‖_◇ ≤ C M⁴ N t_max δ`, `t_max = max_{i,j} |t_i − s_j|`. -/
theorem lemma_3_9 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d n : ℕ) (D : LindbladData n d), D.Admissible →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (e : TestFn (Field n d) → F), IsFockRealization e →
      ∀ U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F),
        IsHPFamily D e U →
      ∀ (St : Stages n) (δ : ℝ), 1 ≤ St.M → 0 < δ → 4 * (St.M : ℝ) ^ 2 * δ ≤ 1 →
        RandomDimReduction.Channel.diamond
            (fun X => stagesChannel e U St δ X - collChannel St D δ X) ≤
          ENNReal.ofReal (C * (St.M : ℝ) ^ 4 * ((n : ℝ) + 1) * St.tmax δ * δ) := by sorry

end LatticeLindbladSim
