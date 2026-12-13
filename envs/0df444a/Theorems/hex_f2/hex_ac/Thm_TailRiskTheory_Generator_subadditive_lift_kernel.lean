-- Prove2me | Theorems.hex_f2.hex_ac.Thm_TailRiskTheory_Generator_subadditive_lift_kernel
-- name    : TailRiskTheory.Generator.subadditive_lift_kernel
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-12T01:43:10.029513+00:00
-- url     : https://prove2.me/theorems/f2ac6b1b-c5ec-5d01-8611-14ac66195ddf
-- title:
--   Variable-level subadditivity transfer kernel: tail-lift triangle inequality for p-tail pairs (theorem 1(ii) reduction child)
-- statement:
--   **Variable-level (V-L) subadditivity transfer kernel — child of Theorem 1(ii), p. 9.** Setting: $(\Omega,\mathcal{F},P)$ an atomless probability space, $p\in(0,1)$, and $\rho$ a subadditive functional on $L^\infty(P)$ (the paper's domain $\mathcal{X}=L^\infty$, p. 5). For bounded random variables $A,B$, write $L \rightsquigarrow A$ (i.e. `IsPTailOf P p L A`) when $L$ realizes the $p$-tail law of $A$: $\mathrm{cdf}_L(x)=\max(\mathrm{cdf}_A(x)-p,0)/(1-p)$ for all $x$ [Eq. (2), p. 6]. **Claim:** for every $A,B\in L^\infty(P)$ there exist tail-lifts $L_A\rightsquigarrow A$, $L_B\rightsquigarrow B$ and $L_C\rightsquigarrow A+B$ such that the tail-lift triangle inequality $\rho(L_C)\le \rho(L_A)+\rho(L_B)$ holds. This is the variable-level lemma hypothesis (V-L) of the countermodel campaign instantiated at the level of a subadditive $\rho$; together with the pair axiom it transfers subadditivity from $\rho$ to the generator $\rho^*$ of Theorem 1(ii). **Honesty notes.** (i) The statement deliberately does NOT require $L_C$ to equal $L_A+L_B$ in law: universal lift-alignment with coupled sums is certified DEAD on asymmetric geometries (families D/E: 12/12 raw coupled-sum targets UNREACHABLE, dual LP + mass-flow certificates), so the kernel asks only for the weaker $\rho$-value inequality, which remains open. (ii) Probe evidence is positive but inconclusive: admissible layer-integral basis 5/5 with slack, zero violations found; the corresponding cone certification is undecided-by-construction on D/E geometries (coordinate mismatch: raw sum laws lie outside the wrapped-cone span). Status: OPEN.
-- source:
--   "A Theory for Measures of Tail Risk", Theorem 1(ii), p. 9 — Prove2Me mission TailRiskTheory.Generator, theorem_1_ii (id 73f3bcba-87c4-42b9-98a1-1ad9cbcbd73d); variable-level transfer-kernel decomposition per the platform Reductions workflow

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

namespace TailRiskTheory.Generator

theorem subadditive_lift_kernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho : (Ω → ℝ) → ℝ) (hsub : IsSubadditive P rho)
    (A B : Ω → ℝ) (hA : A ∈ Linf P) (hB : B ∈ Linf P) :
    ∃ (LA LB LC : Ω → ℝ), LA ∈ Linf P ∧ LB ∈ Linf P ∧ LC ∈ Linf P ∧
      IsPTailOf P p LA A ∧ IsPTailOf P p LB B ∧ IsPTailOf P p LC (fun ω => A ω + B ω) ∧
      rho LC ≤ rho LA + rho LB := by sorry

end TailRiskTheory.Generator
