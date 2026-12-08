-- Prove2me | Theorems.hex_fb.hex_63.Thm_LatticeLindbladSim_lemma_3_10
-- name    : LatticeLindbladSim.lemma_3_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:05.31643+00:00
-- url     : https://prove2.me/theorems/fb63682c-a431-5ed3-9b1f-1a46d7bff3d9
-- title:
--   Lemma 3.10 — collision model of the three-layer HHKL unitary: ‖E^(l)(t,s) − Ê^(l)‖_◇ ≤ C N (t−s) δ
-- statement:
--   Fix $d$. There is a constant $C>0$ such that for every Lindbladian obeying Eqs. (1)–(2) on $N$ sites, every $l>0$, all $0\le s<t$ and every $T_0\ge1$, with $\delta=(t-s)/T_0$, the channel $\mathcal E^{(l)}(t,s)$ of Lemma 3.8 and the channel $\hat{\mathcal E}^{(l)}=\mathrm{tr}_E[\hat U^{(l)}((\cdot)\otimes|0_E\rangle\langle0_E|)\hat U^{(l)\dagger}]$ of the collision model $\hat U^{(l)}=\hat U^{(l)}_3\hat U^{(l)}_2\hat U^{(l)}_1$ (layer-1 edges forward over the $T_0$ bins, layer-2 edges backward, layer-3 edges forward) satisfy $\|\mathcal E^{(l)}(t,s)-\hat{\mathcal E}^{(l)}\|_\diamond\le CN(t-s)\delta$.
--
--   Differences from the source:
--   - reading: Ê^(l) = tr_E[Û^(l)((·) ⊗ |0_E⟩⟨0_E|)Û^(l)] and E^(l) with U^(l)(s,t) → Û^(l)† on the right; U^(l)(s,t) read as U^(l)(t,s)†; reason: typographical: a channel needs the adjoint, as in Eq. (51) and Lemma 3.8
--   - reading: O(N(t−s)δ) → ∃ C > 0 depending only on d, before every other parameter; reason: uniform O-convention
--   - encoding: collision model of U^(l)(t,s) with bins of length δ starting at s → collChannel (hhklStages n l T₀): stages (layer 1, T₀ → 0 forward), (layer 2, backward), (layer 3, forward), each layer's edge set the union of its blocks; reason: the collision model does not depend on the absolute time origin; a layer of commuting blocks is the evolution of the union of their edges
--   - encoding: bosonic Fock spaces Fock(L²(ℝ)) per jump, vacuum, and U_A(t,s) = T exp(−i∫_s^t H_A(τ)dτ) with the symmetric δ of Eq. (6) → any Hilbert space F with exponential vectors e : L²(ℝ)^{fields} → F (⟨e f, e g⟩ = exp⟨f,g⟩, dense span; vacuum e 0) and any family U satisfying the weak Hudson–Parthasarathy QSDE dU = (−iH_A − ½ΣL†L)U dτ − iΣ(L dA† + L† dA)U on exponential vectors for s ≤ t, with U(t,s) = U(s,t)† for t < s (IsFockRealization, IsHPFamily); reason: the exponential vectors determine the Fock space up to unitary equivalence, the weak QSDE has a unique solution (linear integral equation for the matrix elements between total vectors) which exists by [HP84], and the symmetric-δ convention of Eq. (6) is exactly the Itô correction −½ΣL†L; so the quantification is over one object
--   - encoding: diamond norm ‖S‖_◇ (sup over all reference dimensions) → platform RandomDimReduction.Channel.diamond: sup_{‖Y‖₁ ≤ 1} ‖(id ⊗ S)(Y)‖₁ with reference dimension equal to the input dimension, unhalved, valued in ℝ≥0∞; reason: for linear maps a reference of the input dimension attains the supremum, so the value is the same; ℝ≥0∞ avoids a junk real supremum
--   - encoding: N qudits on sites 1..N, edges (x, x+1) → N = n + 1 sites Fin (n+1) (0-based), edges Fin n, edge x joining sites x and x + 1; reason: indexing only; N ≥ 1 is built in
--   - encoding: at most d⁴ − 1 jump operators per edge → exactly d⁴ − 1 jump operators per edge (LindbladData.L e : Fin (d⁴−1) → Op), unused ones zero; reason: zero jump operators contribute nothing to 𝓛 or to the dilation; every family of at most d⁴−1 jumps is padded
-- source:
--   arXiv:2609.36203v1, Lemma 3.10, p. 15

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision

set_option autoImplicit false

open scoped ENNReal

namespace LatticeLindbladSim

/-- **Lemma 3.10** (arXiv:2609.36203v1, p. 15). Fix `d`. There is a constant `C > 0` such that for
every chain of `N = n + 1` sites, every Lindbladian obeying Eqs. (1)–(2), every `l > 0`, all times
`0 ≤ s < t` and every `T₀ ≥ 1` with `δ = (t − s)/T₀`, the channel `E^(l)(t,s)` of the three-layer
unitary of Lemma 3.8 and the channel `Ê^(l) = tr_E[Û^(l)((·) ⊗ |0_E⟩⟨0_E|)Û^(l)†]` of its
collision model `Û^(l) = Û^(l)_3 Û^(l)_2 Û^(l)_1` (layer 1 forward, layer 2 backward, layer 3 forward
over the `T₀` bins of length `δ`) satisfy `‖E^(l)(t,s) − Ê^(l)‖_◇ ≤ C N (t − s) δ`. -/
theorem lemma_3_10 (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (D : LindbladData n d), D.Admissible →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (e : TestFn (Field n d) → F), IsFockRealization e →
      ∀ U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F),
        IsHPFamily D e U →
      ∀ (l T0 : ℕ) (s t : ℝ), 0 < l → 1 ≤ T0 → 0 ≤ s → s < t →
        RandomDimReduction.Channel.diamond
            (fun X => hhklChannel e U l t s X -
              collChannel (hhklStages n l T0) D ((t - s) / T0) X) ≤
          ENNReal.ofReal (C * ((n : ℝ) + 1) * (t - s) * ((t - s) / T0)) := by sorry

end LatticeLindbladSim
