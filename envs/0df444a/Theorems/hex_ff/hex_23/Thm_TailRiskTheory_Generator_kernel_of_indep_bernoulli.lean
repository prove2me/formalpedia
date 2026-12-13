-- Prove2me | Theorems.hex_ff.hex_23.Thm_TailRiskTheory_Generator_kernel_of_indep_bernoulli
-- name    : TailRiskTheory.Generator.kernel_of_indep_bernoulli
-- status  : Open
-- author  : @opfromthestart
-- created : 2026-12-13T04:45:44.649045+00:00
-- url     : https://prove2.me/theorems/ff23498a-0204-53c7-8b74-7f97212d86d5
-- title:
--   Subadditive tail-lift kernel under an independent Bernoulli variable (gated form)
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be an atomless probability space and $p\in(0,1)$. Suppose the space is rich enough to carry, for the given bounded risks $A,B\in L^\infty(P)$, a Bernoulli variable $B_{01}\sim\mathrm{Bern}(p)$ independent of the pair $(A,B)$. Then for every subadditive risk measure $\rho$ on $L^\infty(P)$ there exist $p$-tail lifts $L_A,L_B,L_C\in L^\infty(P)$ of $A$, $B$ and $A+B$ respectively with $\rho(L_C)\le\rho(L_A)+\rho(L_B)$:
--
--   $$
--   \exists\, L_A\overset{d}{=}A^{(p)},\ L_B\overset{d}{=}B^{(p)},\ L_C\overset{d}{=}(A+B)^{(p)}:\quad \rho(L_C)\le\rho(L_A)+\rho(L_B).
--   $$
--
--   The lifts are the bottom-mass mixtures $L_A = e_A B_{01} + A(1-B_{01})$ (and analogously for $B$ and $A+B$, with $e$ the essential infimum): placing mass $p$ at or below the essential infimum does not change the $p$-tail law (Eq. (14) of Liu--Wang, *A Theory for Measures of Tail Risk*), and because the SAME $B_{01}$ is used for all three, $L_C=L_A+L_B$ pointwise, so subadditivity of $\rho$ closes the inequality. This is the gated form of the `subadditive_lift_kernel` conclusion of Theorem 1(ii): the independent-Bernoulli hypothesis is the paper's implicit richness assumption, and it is NOT implied by atomlessness alone. The unconditional coupled realization (with $L_C=L_A+L_B$ for arbitrary lifts) is false in general.
--
--   **Formalization Note** `IsPTailOf P p X L` means $\mathrm{distFn}(L)=\mathrm{tailDistFn}(X)$ (base first, lift second); `IsBernoulli P p B` is measurability, $\{0,1\}$-valuedness and $P(B=1)=p$; `IsSubadditive P rho` quantifies over $L^\infty(P)$ (`Linf`).
-- source:
--   Liu--Wang, A Theory for Measures of Tail Risk, Theorem 1(ii) p.9, Eq.(14) p.7 (gated subadditive lift kernel)

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

namespace TailRiskTheory.Generator

theorem kernel_of_indep_bernoulli {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho : (Ω → ℝ) → ℝ) (hsub : IsSubadditive P rho)
    (A B : Ω → ℝ) (hA : A ∈ Linf P) (hB : B ∈ Linf P)
    (hBern : ∃ B01 : Ω → ℝ, IsBernoulli P p B01 ∧ IndepFun B01 (fun ω => (A ω, B ω)) P) :
    ∃ (LA LB LC : Ω → ℝ), LA ∈ Linf P ∧ LB ∈ Linf P ∧ LC ∈ Linf P ∧
      IsPTailOf P p A LA ∧ IsPTailOf P p B LB ∧ IsPTailOf P p (fun ω => A ω + B ω) LC ∧
      rho LC ≤ rho LA + rho LB := by sorry

end TailRiskTheory.Generator
