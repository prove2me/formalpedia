-- Prove2me | Theorems.hex_e5.hex_79.Thm_QObliqueEig_corollary_12
-- name    : QObliqueEig.corollary_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:28.844395+00:00
-- url     : https://prove2.me/theorems/e579b7cc-2c7f-5610-87af-fe696d69b2a7
-- title:
--   Corollary 12 — geometric decay of A_in^j, A_out^{−j} and the Fourier mode bounds ‖S_0 − Π_in‖ ≤ 4c(1−δ)^n‖Π_in‖, ‖S_m‖ ≤ 4c‖Π_in‖ (corrected: δ_eig ≤ 1 in part 1(b), Π_in ≠ 0 in part 2)
-- statement:
--   Let $A$ have no eigenvalue on the unit circle, Riesz projector $\Pi_{\rm in}$ (37), compressions $A_{\rm in}$, $A_{\rm out}$ on $\mathcal H_{\rm in}$, $\mathcal H_{\rm out}$, and $S_m$ (65).
--   1. If $A_{\rm in}$ and $A_{\rm out}^{-1}$ admit spectral sets with constant $c\ge1$ and gap $0<\delta<1$ (51), then $\|A_{\rm in}^j\|\le c(1-\delta)^j$ and $\|A_{\rm out}^{-j}\|\le c(1-\delta)^j$ for all $j\ge0$ (78). (a) This holds with $c=1+\sqrt2$, $\delta=\delta_{\rm num}$ under (47). (b) It holds with $c=\kappa_V$, $\delta=\delta_{\rm eig}/2$ under (48) when $\delta_{\rm eig}\le1$ (formally: for every lower bound $0<\delta_e\le\delta_{\rm eig}$ with $\delta_e\le1$, with $\delta=\delta_e/2$).
--   2. If $\Pi_{\rm in}\ne0$ and (78) holds with $c\ge1$, $0<\delta<1$, then for every integer $n\ge\frac1\delta\log(2c)$: (a) $\|S_0-\Pi_{\rm in}\|\le4c(1-\delta)^n\|\Pi_{\rm in}\|$ (79); (b) $\|S_m\|\le4c\|\Pi_{\rm in}\|$ for $0\le m\le n-1$ (80).
--
--   Differences from the source:
--   - correction: part 1(b), δ = δ_eig/2 for every A satisfying (48) → δ_eig ≤ 1 (a known lower bound δe with 0 < δe ≤ δ_eig and δe ≤ 1, δ = δe/2); reason: the proof's step 1/(1 + δ_eig) ≤ 1 − δ_eig/2 holds exactly when δ_eig ≤ 1; counterexample to the printed claim: N = 1, A = (4): Π_in = 0, δ_eig = 3, κ_V = 1, and (78) at j = 1 claims ‖A_out⁻¹‖ = 1/4 ≤ 1 − 3/2 < 0 (likewise A = (2.5), δ_eig = 1.5: 0.4 ≤ 0.25 fails); excluded case: δ_eig > 1, which forces Spec_in(A) = ∅; every A with Spec_in(A) ≠ ∅ has δ_eig ≤ 1 and is covered
--   - correction: part 2, no condition on Π_in → Π_in ≠ 0 (Spec_in(A) ≠ ∅); reason: the proof uses ‖Π_out‖ = ‖Π_in‖ (Lemma 8), which needs Π_in ≠ 0; counterexample to the printed claim: N = 1, A = (2), c = 1, δ = 1/2, n = 2 ≥ 2 log 2: Π_in = 0, (78) holds (A_out⁻¹ = 1/2), but S_0 = ((1 − 2)⁻¹ + (1 + 2)⁻¹)/2 = −1/3 ≠ 0 = 4c(1 − δ)^n‖Π_in‖, and (80) at m = 0 fails the same way; excluded case: A has no eigenvalue inside the unit disk (Π_in = 0), where (79) and (80) fail for every N ≥ 1 because S_0 = −A_out^{−n}(I − A_out^{−n})⁻¹ ≠ 0
--   - reading: A has no eigenvalue on the unit circle (standing in Appendices A.2 and B) → hypothesis NoUnitEig A; reason: needed for Π_in (37), the resolvents and S_m to be defined; it is the standing assumption of the sections
--   - encoding: spectra, numerical ranges and spectral sets of a compression A_in = AΠ_in (A_out, A_out⁻¹) → the same notions for the restriction of A to H_in = Im Π_in (H_out = Im(I − Π_in)) with the inherited inner product (inRestr, outRestr, outRestrInv = Ring.inverse of the restriction); reason: the convention stated on p. 22 after (51); the restriction to H_out is invertible, so Ring.inverse is the inverse
--   - reading: part 2: "whenever (78) holds" (c, δ from part 1) → hypotheses 1 ≤ c, 0 < δ < 1 and (78) for every j; reason: c and δ are the constant and gap of (51) in part 1
--   - encoding: Definition 1 requires c ≥ 1 of a spectral set → IsSpectralSet omits c ≥ 1, and the theorem assumes 1 ≤ c; reason: same instances
--   - encoding: κ_V = max(‖V_in‖‖V_in⁻¹‖, ‖V_out‖‖V_out⁻¹‖) and δ_eig = min_λ ||λ| − 1| (48) → BlocksDiag A Π κ (eigenbasis matrices V_in, V_out with both condition numbers ≤ κ) and EigGapLB A δe (0 < δe ≤ ||λ| − 1| for every eigenvalue); reason: taking κ := κ_V and δe := δ_eig gives the source; for algorithms these are the known bounds of p. 20
-- source:
--   arXiv:2609.40254v1, Corollary 12, p. 27

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Corollary 12** (Fourier mode bounds; arXiv:2609.40254v1, p. 27), corrected: part 1(b) is
stated for `δ_eig ≤ 1` and part 2 for `Π_in ≠ 0`. Let `A` have no eigenvalue on the unit circle, Riesz projector `Π_in`
(37), compressions `A_in`, `A_out` on `H_in`, `H_out`, and `S_m` (65).
1. If `A_in` and `A_out⁻¹` admit spectral sets with constant `c ≥ 1` and gap `0 < δ < 1` (51), then
   `‖A_in^j‖ ≤ c(1 − δ)^j` and `‖A_out^{−j}‖ ≤ c(1 − δ)^j` for all `j ≥ 0` (78) (operator norms on
   `H_in`, `H_out`). In particular (78) holds (a) with `c = 1 + √2`, `δ = δ_num` under (47);
   (b) with `c = κ_V`, `δ = δ_eig/2` under (48), for a lower bound `0 < δ_e ≤ δ_eig` with `δ_e ≤ 1`
   (the case `δ_eig > 1`, which forces `Spec_in(A) = ∅`, is false as printed).
2. Whenever (78) holds (with `c ≥ 1`, `0 < δ < 1`), for every `n ≥ (1/δ) log(2c)`:
   (a) `‖S_0 − Π_in‖ ≤ 4c(1 − δ)^n ‖Π_in‖` (79); (b) `‖S_m‖ ≤ 4c‖Π_in‖` for `0 ≤ m ≤ n − 1` (80). -/
theorem corollary_12 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) :
    (∀ c δ : ℝ, 1 ≤ c → 0 < δ → δ < 1 → HasSpectralSetsGap A (rieszCircle A) c δ →
      ∀ j : ℕ, endNorm (V := inSub (rieszCircle A)) (inRestr A (rieszCircle A) ^ j) ≤ c * (1 - δ) ^ j ∧ endNorm (V := outSub (rieszCircle A)) (outRestrInv A (rieszCircle A) ^ j) ≤ c * (1 - δ) ^ j) ∧
    (∀ δn : ℝ, 0 < δn → δn < 1 → NumRangeGap A (rieszCircle A) δn →
      ∀ j : ℕ, endNorm (V := inSub (rieszCircle A)) (inRestr A (rieszCircle A) ^ j) ≤ (1 + Real.sqrt 2) * (1 - δn) ^ j ∧
        endNorm (V := outSub (rieszCircle A)) (outRestrInv A (rieszCircle A) ^ j) ≤ (1 + Real.sqrt 2) * (1 - δn) ^ j) ∧
    (∀ κ δe : ℝ, 0 < δe → δe ≤ 1 → BlocksDiag A (rieszCircle A) κ → EigGapLB A δe →
      ∀ j : ℕ, endNorm (V := inSub (rieszCircle A)) (inRestr A (rieszCircle A) ^ j) ≤ κ * (1 - δe / 2) ^ j ∧ endNorm (V := outSub (rieszCircle A)) (outRestrInv A (rieszCircle A) ^ j) ≤ κ * (1 - δe / 2) ^ j) ∧
    (∀ c δ : ℝ, 1 ≤ c → 0 < δ → δ < 1 → rieszCircle A ≠ 0 →
      (∀ j : ℕ, endNorm (V := inSub (rieszCircle A)) (inRestr A (rieszCircle A) ^ j) ≤ c * (1 - δ) ^ j ∧ endNorm (V := outSub (rieszCircle A)) (outRestrInv A (rieszCircle A) ^ j) ≤ c * (1 - δ) ^ j) →
      ∀ n : ℕ, (1 / δ) * Real.log (2 * c) ≤ n →
        specNorm (dftRes A n 0 - rieszCircle A) ≤ 4 * c * (1 - δ) ^ n * specNorm (rieszCircle A) ∧
        ∀ m : ℕ, m < n → specNorm (dftRes A n m) ≤ 4 * c * specNorm (rieszCircle A)) := by sorry

end QObliqueEig
