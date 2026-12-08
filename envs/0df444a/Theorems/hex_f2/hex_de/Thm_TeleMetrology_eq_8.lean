-- Prove2me | Theorems.hex_f2.hex_de.Thm_TeleMetrology_eq_8
-- name    : TeleMetrology.eq_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:34.446287+00:00
-- url     : https://prove2.me/theorems/f2dec8f1-f7ad-5aa0-905f-51464dfed091
-- title:
--   Eq. (8): $\mathrm{Var}(p)\ge p(1-p)/n$ for depolarizing, dephasing and erasure channels, with Eqs. (69), (73) (corrected: QCRB regularity)
-- statement:
--   For each of the three families $p\mapsto\mathcal E_p$ — the qubit depolarizing channel, the qubit dephasing channel, and the qudit erasure channel $\mathbb C^d\to\mathbb C^{d+1}$ for every $d\ge1$ — with parameter set $[0,1]$, every $p\in(0,1)$ and every $n\ge1$:
--   (a) the adaptive QFI is $\bar I^n_p=n/[p(1-p)]$;
--   (b) for every valid adaptive protocol and every real-valued measurement of its output giving an estimate of $p$ that is locally unbiased at $p$ with second moment continuous at $p$, $\mathrm{Var}(p)\ge p(1-p)/n$;
--   (c) the bound is achievable: the QFI of $p\mapsto\rho_{\mathcal E_p}^{\otimes n}$ (non-adaptive protocol) is $n/[p(1-p)]$, and some real-valued measurement of $\rho_{\mathcal E_p}^{\otimes n}$ gives a locally unbiased estimate (second moment continuous at $p$) with variance exactly $p(1-p)/n$.
--
--   Differences from the source:
--   - reading: 8[1 − F(ρ_θ, ρ_{θ+dθ})]/dθ² with infinitesimal dθ (Eqs. (1), (7)) → limsup of 8(1 − F(ρ_θ, ρ_θ'))/(θ' − θ)² as θ' → θ inside Θ \ {θ}, valued in [0, ∞] (qfiOf); reason: the paper's expression whenever the limit exists; the limsup needs no differentiability and makes the identities exact
--   - encoding: Var(θ) ≥ 1/Ī^n_θ for the estimate obtained by measuring the output (p. 2) → a real-valued measurement is an affine map from states to Borel probability measures on ℝ (a POVM on ℝ); the bound is written (Ī^n_θ)⁻¹ ≤ Var in [0, ∞] with 1/∞ = 0; θ must be an accumulation point of Θ; reason: Lean convention; at an isolated point of Θ no derivative of the mean is defined, and with Ī = ∞ the product form Ī·Var ≥ 1 would fail at Var = 0
--   - correction: QCRB quoted from [1, 2] for an unbiased estimator, without regularity conditions → the estimator is locally unbiased at θ (finite second moments near θ, mean θ at θ, derivative of the mean 1) and its second moment is continuous at θ; reason: standard regularity of the Cramér-Rao bound (the paper quotes the QCRB [1, 2] and notes discontinuities of fidelity and QFI at border points, PDF 19); the continuity premise controls the variance at θ + dθ in the fidelity form of the bound. Excluded cases: estimators whose second moment jumps at θ
--   - generalization: 'asymptotically achievable bound' → (c): attained exactly for every n ≥ 1 by a measurement of ρ_{E_p}^{⊗n}; reason: exact attainment for every n implies asymptotic achievability (the Choi families have constant rank on (0, 1))
--   - generalization: erasure channel in the main text's qubit context (p. 3) → qudit erasure channel for every d ≥ 1 (Eq. (70)); reason: Sec. IV (Eqs. (70)-(73)) treats the qudit erasure channel; d = 2 is the qubit case
--   - encoding: probability p ∈ (0, 1) → parameter set [0, 1] (where the channels are defined), statements at p ∈ (0, 1); reason: the QFI limsup at an interior point does not depend on the choice
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, Eq. (8), p. 3

import Mathlib
import Definitions.hex_80.hex_1d.Def_TeleMetrology_PauliErasure

open MeasureTheory
open scoped ENNReal

namespace TeleMetrology

/-- **Eq. (8)**, p. 3 (arXiv:1609.02160v3), with Eqs. (69), (73), p. 13: for the qubit
depolarizing channel, the qubit dephasing channel and the qudit erasure channel (every `d ≥ 1`)
with probability `p ∈ (0, 1)` (parameter set `[0, 1]`) and `n ≥ 1` probings:
(a) the adaptive QFI is `n/[p(1 − p)]`;
(b) every real-valued measurement of the output of any valid adaptive protocol giving a locally
unbiased estimate of `p` (second moment continuous at `p`) has `Var(p) ≥ p(1 − p)/n`;
(c) the bound is achievable: the QFI of `ρ_{E_p}^{⊗n}` (non-adaptive protocol) is `n/[p(1 − p)]`
and some measurement of `ρ_{E_p}^{⊗n}` gives a locally unbiased estimate with variance exactly
`p(1 − p)/n`. -/
theorem eq_8 :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, 1 ≤ n →
      adaptiveQFI (Set.Icc 0 1) depolarizing n p = ENNReal.ofReal (n / (p * (1 - p))) ∧
      (∀ P : Protocol 2 2 n, P.IsValid →
        ∀ law : Matrix P.Out P.Out ℂ → Measure ℝ, IsRealMeasurementOn IsDensity law →
          IsLocallyUnbiased (Set.Icc 0 1) law (fun t => P.output (depolarizing t)) p →
          SecondMomentContinuous (Set.Icc 0 1) law (fun t => P.output (depolarizing t)) p →
          p * (1 - p) / n ≤ estVar law (fun t => P.output (depolarizing t)) p) ∧
      qfi (Set.Icc 0 1) (fun t => tensorPow (choi (depolarizing t)) n) p =
        ENNReal.ofReal (n / (p * (1 - p))) ∧
      ∃ law : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ → Measure ℝ,
        IsRealMeasurementOn IsDensity law ∧
        IsLocallyUnbiased (Set.Icc 0 1) law (fun t => tensorPow (choi (depolarizing t)) n) p ∧
        SecondMomentContinuous (Set.Icc 0 1) law (fun t => tensorPow (choi (depolarizing t)) n) p ∧
        estVar law (fun t => tensorPow (choi (depolarizing t)) n) p = p * (1 - p) / n) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, 1 ≤ n →
      adaptiveQFI (Set.Icc 0 1) dephasing n p = ENNReal.ofReal (n / (p * (1 - p))) ∧
      (∀ P : Protocol 2 2 n, P.IsValid →
        ∀ law : Matrix P.Out P.Out ℂ → Measure ℝ, IsRealMeasurementOn IsDensity law →
          IsLocallyUnbiased (Set.Icc 0 1) law (fun t => P.output (dephasing t)) p →
          SecondMomentContinuous (Set.Icc 0 1) law (fun t => P.output (dephasing t)) p →
          p * (1 - p) / n ≤ estVar law (fun t => P.output (dephasing t)) p) ∧
      qfi (Set.Icc 0 1) (fun t => tensorPow (choi (dephasing t)) n) p =
        ENNReal.ofReal (n / (p * (1 - p))) ∧
      ∃ law : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ → Measure ℝ,
        IsRealMeasurementOn IsDensity law ∧
        IsLocallyUnbiased (Set.Icc 0 1) law (fun t => tensorPow (choi (dephasing t)) n) p ∧
        SecondMomentContinuous (Set.Icc 0 1) law (fun t => tensorPow (choi (dephasing t)) n) p ∧
        estVar law (fun t => tensorPow (choi (dephasing t)) n) p = p * (1 - p) / n) ∧
    (∀ d : ℕ, 1 ≤ d →
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, 1 ≤ n →
        adaptiveQFI (Set.Icc 0 1) (erasure d) n p = ENNReal.ofReal (n / (p * (1 - p))) ∧
        (∀ P : Protocol d (d + 1) n, P.IsValid →
          ∀ law : Matrix P.Out P.Out ℂ → Measure ℝ, IsRealMeasurementOn IsDensity law →
            IsLocallyUnbiased (Set.Icc 0 1) law (fun t => P.output (erasure d t)) p →
            SecondMomentContinuous (Set.Icc 0 1) law (fun t => P.output (erasure d t)) p →
            p * (1 - p) / n ≤ estVar law (fun t => P.output (erasure d t)) p) ∧
        qfi (Set.Icc 0 1) (fun t => tensorPow (choi (erasure d t)) n) p =
          ENNReal.ofReal (n / (p * (1 - p))) ∧
        ∃ law : Matrix (Fin n → Fin d × Fin (d + 1)) (Fin n → Fin d × Fin (d + 1)) ℂ → Measure ℝ,
          IsRealMeasurementOn IsDensity law ∧
          IsLocallyUnbiased (Set.Icc 0 1) law (fun t => tensorPow (choi (erasure d t)) n) p ∧
          SecondMomentContinuous (Set.Icc 0 1) law (fun t => tensorPow (choi (erasure d t)) n) p ∧
          estVar law (fun t => tensorPow (choi (erasure d t)) n) p = p * (1 - p) / n)) := by sorry

end TeleMetrology
