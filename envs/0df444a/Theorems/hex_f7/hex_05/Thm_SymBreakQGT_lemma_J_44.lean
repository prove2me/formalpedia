-- Prove2me | Theorems.hex_f7.hex_05.Thm_SymBreakQGT_lemma_J_44
-- name    : SymBreakQGT.lemma_J_44
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:14:55.003951+00:00
-- url     : https://prove2.me/theorems/f705bf4c-5474-5a08-af16-dd0b2cf0951b
-- title:
--   Lemma J.44 — coherent-state truncation: 1 − t_X ≤ 2^{−N_n}, ‖Π_m|X⟩‖ ≤ 2^{−m/2}, t_X ≥ 1/2
-- statement:
--   **Lemma J.44** (coherent-state truncation; arXiv:2609.11926v3, SM p. 87). Under the scale conditions
--   (J.316), for all sufficiently large `n`, any `X ∈ K_hor` with `‖X‖ ≤ 3n^β̄` and any `m ≥ N_n`:
--   `1 − t_X ≤ 2^{−N_n}` and `‖Π_m|X⟩‖ ≤ 2^{−m/2} ≤ 2^{−N_n/2}` (J.324), where `t_X = ‖P_{≤N_n}|X⟩‖²`
--   (J.323); in particular `t_X ≥ 1/2`.
--
--   Differences from the source:
--   - encoding: the scale conditions (J.316) and L_n, N_n, β̄, δ_n → ScaleConditions η β α, cutL, cutN, betaBar, deltaN; reason: literal transcription
--   - encoding: Z ∈ K_hor, F_hor = Γ_s(K_hor), Φ_Z → coordinates z_kl, (k,l) ∈ J = {μ_k > μ_l}, in the basis E_kl (I.33); F_hor is the |J|-mode Fock space; reason: (I.33)-(I.34) give the identification; ‖Z‖² = Σ|z_kl|²
--   - encoding: operators on a bosonic Fock space, trace norm, channels on trace-class operators → coefficient arrays in the number basis (M → ℕ), the published Dependency50.P33 traceSize (trace norm in ℝ≥0∞) and IsTraceClassChannel; reason: no energy cutoff; same objects
--   - encoding: a structural constant (independent of n, λ, Z) / for all sufficiently large n → ∃ C before ∀ᶠ n and before every ∀ over λ, Z, X; reason: quantifier order of a structural constant
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma J.44, SM p. 87 (PDF 97)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN
import Definitions.hex_85.hex_52.Def_SymBreakQGT_FockTools

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma J.44** (coherent-state truncation; arXiv:2609.11926v3, SM p. 87). Under the scale conditions
(J.316), for all sufficiently large `n`, any `X ∈ K_hor` with `‖X‖ ≤ 3n^β̄` and any `m ≥ N_n`:
`1 − t_X ≤ 2^{−N_n}` and `‖Π_m|X⟩‖ ≤ 2^{−m/2} ≤ 2^{−N_n/2}` (J.324), where `t_X = ‖P_{≤N_n}|X⟩‖²`
(J.323); in particular `t_X ≥ 1/2`. -/
theorem lemma_J_44 {d : Type} [Fintype d] [DecidableEq d]
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsState ρ₀) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ₀ μ e)
    (η β α : ℝ) (hsc : ScaleConditions η β α) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x : JMode μ → ℂ, khorNorm x ≤ 3 * (n : ℝ) ^ betaBar β η →
      let tX : ℝ := ∑' y, if numTot y ≤ cutN η n then ‖coherentVec x y‖ ^ 2 else 0
      1 - tX ≤ (2 : ℝ) ^ (-(cutN η n : ℝ)) ∧
      (∀ m : ℕ, cutN η n ≤ m →
        fockNorm (fun y => if numTot y = m then coherentVec x y else 0) ≤ (2 : ℝ) ^ (-(m : ℝ) / 2) ∧
        (2 : ℝ) ^ (-(m : ℝ) / 2) ≤ (2 : ℝ) ^ (-(cutN η n : ℝ) / 2)) ∧
      1 / 2 ≤ tX := by sorry

end SymBreakQGT
