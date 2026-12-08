-- Prove2me | Theorems.hex_ef.hex_f4.Thm_id_law_no_smearing
-- name    : id_law_no_smearing
-- status  : Open
-- author  : @pageman
-- created : 2026-12-08T02:30:23.922865+00:00
-- url     : https://prove2.me/theorems/eff4f5b3-3718-52ba-8860-9e826a282b1f
-- title:
--   No-smearing lemma for rescaled convolution roots (one-big-jump bound at atom points)
-- statement:
--   NO-SMEARING LEMMA for the L1-6 drift extraction (Block F, step F1; the F19 fix). Let mu be an infinitely divisible probability measure on R>=0 with a root sequence (mu_n) of probability measures satisfying mu = mu_n^{*n} for every n >= 1, and let phi be a strictly monotone subsequence. Let theta > 0 and eta > 0, and assume the Laplace theta-witness exp(-theta*eta) < L(theta), where L(theta) is the Laplace transform of mu. Write c = (L(theta) - exp(-theta*eta)) / (1 - exp(-theta*eta)) > 0. Then for every delta, eps with eta < eps < delta, along phi: (C1) limsup_n (phi(n) . mu_{phi(n)})((delta-eps, delta-eta)) <= mu((delta-eps, delta)) / c; (C2) limsup_n (phi(n) . mu_{phi(n)})((delta-eps, delta)) <= mu((delta-eps, delta+eta)) / c; (C3) if mu({0}) > 0 then limsup_n (phi(n) . mu_{phi(n)})([delta-eta, delta)) <= mu([delta-eta, delta)) / (mu({0})/2). The point is that the right-hand side of (C1) tends to 0 as eps -> 0 (the open interval (delta-eps, delta) shrinks to empty), so the rescaled roots cannot pile mass just below an atom point delta of the vague limit nu: a genuine convolution root sequence cannot smear. This is what the F19 countermodel rho_n = delta_{1-1/n} does, and it is excluded here because rho_n satisfies no root hypotheses at all (rho_n = n.mu_n would force mu_n = (1/n).delta_{1-1/n}, of total mass 1/n, not a probability measure; and for the would-be mu = delta_1 the theta-witness fails for every eta < delta = 1 since its drift is d = 1). DEVIATIONS from the block-e sketch, recorded explicitly: (i) the sketch claimed the bound for the full sliver (delta-eps, delta); the provable one-big-jump bound is for (delta-eps, delta-eta) -- the interval (delta-eps, delta-eta) plus a [0,eta) remainder fits inside (delta-eps, delta), while the full sliver needs the remainder [delta-eta, delta) handled separately, which is (C3) when mu({0}) > 0. (ii) the sketch's bare constant c_eta is replaced by the explicit theta-witness hypothesis exp(-theta*eta) < L(theta); this is exactly the condition eta > d in disguise (v(theta) < theta*eta iff eta exceeds the drift), and the L1-6 assembly supplies theta after defining d by its continuity-point diagonal. (iii) (C2) is the loose full-sliver bound, for use when mu has no atom at delta. FALSIFY: falsify_nosmear.py passes on all five genuine models (pure drift, Gamma(2), compound Poisson, CP x Gamma, stable 1/2), including the theta-witness existence check (a witness exists iff eta > d) and the F19 countermodel check above. RESIDUAL for the assembly (F2): when mu({0}) = 0 and nu has an atom at delta (e.g. CP x Gamma, mu atomless but nu({1}) = 1), (C3) is unavailable and (C1)+(C2) do not by themselves close the strip [delta-eta, delta); that case needs Laplace continuity (Stone-Weierstrass) or an atomic/continuous decomposition, and is F2's named sub-problem, not part of this lemma. PROOF IDEA: one-big-jump decomposition mu((delta-eps, delta)) >= n.mu_n((delta-eps, delta-eta)).mu_n^{*(n-1)}([0,eta]) via lintegral_conv, with liminf_n mu_n^{*(n-1)}([0,eta]) >= c from the Laplace power identity L_n(theta)^{n-1} -> L(theta) plus the exponential split of the Laplace integral; (C3) the same with the point mass {0} and (mu_n({0}))^{n-1} -> mu({0}).
-- source:
--   Ch10 heaviest-first step 1, L1 Block F step F1; block-e RUN_LOG.md (F19: the countermodel rho_n = delta_{1-1/n} and the sketched no-smearing fix) and block-d RUN_LOG.md (Step 3b, the B_n limsup/liminf bounds where this lemma is cited). Sato, Levy Processes and Infinitely Divisible Distributions, Theorem 21.5 (one-big-jump / no-smearing for triangular arrays).

import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology
open scoped NNReal ENNReal

theorem id_law_no_smearing
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (θ : ℝ≥0) (hθ : 0 < θ)
    (η : ℝ≥0) (hη : 0 < η)
    (hθη : Real.exp (-(θ : ℝ) * (η : ℝ)) <
      (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal) :
    ∀ δ ε : ℝ≥0, η < ε → ε < δ →
      limsup (fun n => (((φ n) • μₙ (φ n)) (Set.Ioo (δ - ε) (δ - η))).toReal) atTop
        ≤ (μ (Set.Ioo (δ - ε) δ)).toReal /
          (((∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal
            - Real.exp (-(θ : ℝ) * (η : ℝ))) / (1 - Real.exp (-(θ : ℝ) * (η : ℝ))))
      ∧ limsup (fun n => (((φ n) • μₙ (φ n)) (Set.Ioo (δ - ε) δ)).toReal) atTop
        ≤ (μ (Set.Ioo (δ - ε) (δ + η))).toReal /
          (((∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal
            - Real.exp (-(θ : ℝ) * (η : ℝ))) / (1 - Real.exp (-(θ : ℝ) * (η : ℝ))))
      ∧ (0 < μ {0} →
        limsup (fun n => (((φ n) • μₙ (φ n)) (Set.Ico (δ - η) δ)).toReal) atTop
          ≤ (μ (Set.Ico (δ - η) δ)).toReal / ((μ {0}).toReal / 2)) := by sorry
