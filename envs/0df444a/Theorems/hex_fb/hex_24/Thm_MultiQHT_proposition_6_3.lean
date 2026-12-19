-- Prove2me | Theorems.hex_fb.hex_24.Thm_MultiQHT_proposition_6_3
-- name    : MultiQHT.proposition_6_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:34.166478+00:00
-- url     : https://prove2.me/theorems/fb24e194-0492-5d4e-850e-7cf5dc379cfa
-- title:
--   Proposition 6.3 — one-shot relations between $\mathrm{Err}^{(I)}_\mu(\rho\|\sigma)$ and the Nussbaum–Szkoła type-I errors, via $\mathrm{HM}_s$
-- statement:
--   Let $\rho,\sigma$ be density operators on a separable Hilbert space with Nussbaum–Szkoła distributions $(P,Q)$, let $\mu\ge0$ and $s\in(0,1)$. Then:
--
--   (115) $\mathrm{Err}^{(I)}_\mu(\rho\|\sigma)\le\sup_{\gamma\ge0}\{\mathrm{HM}_s(\rho,\gamma\sigma)-\gamma\mu\}\le\frac1{1-s}\mathrm{Err}^{(I)}_{s\mu}(P\|Q)$;
--
--   (116) $\mathrm{Err}^{(I)}_\mu(\rho\|\sigma)\ge\sup_{\gamma\ge0}\{(1-s)\mathrm{HM}_s(\rho,\gamma\sigma)-\frac{1-s}{s}\gamma\mu\}\ge(1-s)\mathrm{Err}^{(I)}_{\mu/s}(P\|Q)$.
--
--   Differences from the source:
--   - encoding: trace-class operators and Tr on a separable Hilbert space; Tr of a real quantity → published IsModulusTraceClass and basisOperatorTrace (scalar field ℂ); real quantities as the real part of the trace; reason: the basis trace is the trace on trace-class operators and is basis independent; every trace compared is real; same instances
--   - encoding: spectral decompositions A = Σ a_i|u_i⟩⟨u_i|, B = Σ b_j|v_j⟩⟨v_j| defining the Nussbaum–Szkoła distributions (Definition 2.1) → arbitrary complete orthonormal eigenbases (HilbertBasis u, eigenvalues a with A u_i = a_i u_i, zero eigenvalues included), the statement holding for every choice; reason: every Nussbaum–Szkoła quantity used is independent of the choice of eigenbasis, and such eigenbases exist for positive trace-class operators; the paper quantifies over any decomposition
--   - encoding: HM_s(ρ, γσ) → harmonicMean s a u (γ b) v: the eigenbasis v of σ with eigenvalues γ b_j; reason: γσ has the eigenbasis v with eigenvalues γ b_j, so its Nussbaum–Szkoła pair with ρ is (P, γQ); γ = 0 gives 0
--   - encoding: Err^{(I)}(P‖Q) of the Nussbaum–Szkoła distributions → classicalErrI: (106) with randomized tests T : ι × κ → [0, 1]; reason: Tr[P(1 − T)] and Tr[QT] for diagonal P, Q depend only on the diagonal of T, and the diagonals of tests 0 ≤ T ≤ 1 are exactly the functions into [0, 1]; same value
--   - encoding: sup_{γ≥0} {…} → sSup of the set of values over γ ≥ 0; reason: the sets are nonempty and bounded above, by 1/(1−s) for HM_s(ρ,γσ) ≤ Tr ρ/(1−s), and by 1, so sSup is their supremum
-- source:
--   arXiv:2606.06246v1, Proposition 6.3, p. 15

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_ee.hex_20.Def_HayashiHoeffding_IsDensityOp
import Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators
import Definitions.hex_c9.hex_71.Def_MultiQHT_Testing

open QAlgorithms.Papers.Independent.Next46.P02

/-!
Proposition 6.3 of H.-C. Cheng and P.-C. Liu, arXiv:2606.06246v1, p. 15 (one-shot relations), for
density operators on a separable, possibly infinite-dimensional Hilbert space.

* `(P, Q)` are the Nussbaum–Szkoła distributions of arbitrary complete orthonormal eigenbases
  `(u, a)` of `ρ` and `(v, b)` of `σ`; `γσ` has eigenbasis `v` with eigenvalues `γ b_j`, so
  `HM_s(ρ, γσ) = harmonicMean s a u (γ b) v` (its Nussbaum–Szkoła pair is `(P, γQ)`).
* `Err^{(I)}(P‖Q)` is (106) for the diagonal operators `P, Q`, i.e. with randomized tests
  `T : ι × κ → [0, 1]` (`classicalErrI`).
* The suprema over `γ ≥ 0` are `sSup` of nonempty sets bounded above (by `1/(1 − s)` and `1`).
-/

namespace MultiQHT

/-- Proposition 6.3: for every `μ ≥ 0` and `s ∈ (0, 1)`,
(115) `Err^{(I)}_μ(ρ‖σ) ≤ sup_{γ≥0} {HM_s(ρ, γσ) − γμ} ≤ (1 − s)⁻¹ Err^{(I)}_{sμ}(P‖Q)` and
(116) `Err^{(I)}_μ(ρ‖σ) ≥ sup_{γ≥0} {(1 − s) HM_s(ρ, γσ) − ((1 − s)/s) γμ} ≥ (1 − s) Err^{(I)}_{μ/s}(P‖Q)`. -/
theorem proposition_6_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ρ σ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) (hσ : HayashiHoeffding.IsDensityOp σ)
    {ι κ : Type*} (u : HilbertBasis ι ℂ H) (a : ι → ℝ) (hu : IsEigenbasis ρ u a)
    (v : HilbertBasis κ ℂ H) (b : κ → ℝ) (hv : IsEigenbasis σ v b)
    (μ : ℝ) (hμ : 0 ≤ μ) (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    -- (115)
    errI μ ρ σ ≤ sSup {x : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧
        x = harmonicMean s a u (fun j => γ * b j) v - γ * μ} ∧
    sSup {x : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧ x = harmonicMean s a u (fun j => γ * b j) v - γ * μ} ≤
        1 / (1 - s) * classicalErrI (s * μ) (nsP a u v) (nsQ u b v) ∧
    -- (116)
    sSup {x : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧
        x = (1 - s) * harmonicMean s a u (fun j => γ * b j) v - (1 - s) / s * γ * μ} ≤
        errI μ ρ σ ∧
    (1 - s) * classicalErrI (μ / s) (nsP a u v) (nsQ u b v) ≤
      sSup {x : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧
        x = (1 - s) * harmonicMean s a u (fun j => γ * b j) v - (1 - s) / s * γ * μ} := by sorry

end MultiQHT
