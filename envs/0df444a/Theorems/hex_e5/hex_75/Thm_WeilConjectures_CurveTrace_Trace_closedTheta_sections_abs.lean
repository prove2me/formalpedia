-- Prove2me | Theorems.hex_e5.hex_75.Thm_WeilConjectures_CurveTrace_Trace_closedTheta_sections_abs
-- name    : WeilConjectures.CurveTrace.Trace.closedTheta_sections_abs
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T22:04:41.072347+00:00
-- url     : https://prove2.me/theorems/e57544d9-78cd-5455-880f-60123fab6d08
-- title:
--   The strict Frobenius of a finite pushforward, on global sections
-- statement:
--   Let $g:Y'\to Y$ be a finite morphism, $\sigma:Y\to Y$ and $\sigma':Y'\to Y'$ automorphisms with $g\circ\sigma'=\sigma\circ g$, $K$ a bounded below complex of sheaves of $\mathbb Z/n$-modules on $Y'_{\text{ét}}$ and $\varphi:\sigma'^*K\to K$. Under the termwise identification $\Gamma(Y,g_*K)\cong\Gamma(Y',K)$, the strict map on global sections induced by $\sigma$ and by the composite of the base change map $\sigma^*g_*K\to g_*\sigma'^*K$ with $g_*(\varphi)$ equals the strict map on global sections induced by $\sigma'$ and $\varphi$.
--
--   **Formalization Note.** This is `closedTheta_sections` for an arbitrary complex and Frobenius; the closed-part statement is its instance.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 1 and 2, p. 19; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959), p. 84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Trace
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) [IsFinite g] (σ : Y ⟶ Y) [IsIso σ]
  (σ' : Y' ⟶ Y') [IsIso σ'] (hσ : σ' ≫ g = g ≫ σ)
set_option maxHeartbeats 400000

theorem WeilConjectures.CurveTrace.Trace.closedTheta_sections_abs (K : CochainComplex.Plus (Sheaves Y' n))
    (φ : (coefficientPullback n σ').mapCochainComplexPlus.obj K ⟶ K) :
    strictPullbackMap (nativeSections Y n) (coefficientPullback n σ) (nativeSections Y n)
        (nativeSectionsPullbackIso n σ).hom
        ((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.obj K) _ _ (Iso.refl _)
        (bcPlus n g σ σ' hσ K ≫ (CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.map φ) ≫
      (pushedSectionsPlusIso n g K).hom =
    (pushedSectionsPlusIso n g K).hom ≫
      strictPullbackMap (nativeSections Y' n) (coefficientPullback n σ') (nativeSections Y' n)
        (nativeSectionsPullbackIso n σ').hom K _ _ (Iso.refl _) φ := by sorry
