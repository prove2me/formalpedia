-- Prove2me | Theorems.hex_f1.hex_55.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormOver_components
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNormOver_components
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:57:01.388509+00:00
-- url     : https://prove2.me/theorems/f155e3ba-20a4-5d06-9aa0-ddd1c94466de
-- title:
--   The norm splits over components
-- statement:
--   Here $f:X\to Y$ is finite and flat over a locally noetherian $Y$, and the norm of $f$ sends functions on $f^{-1}(V)$ to functions on $V$. If $f^{-1}(V)$ is a finite disjoint union of $C_i$ and $\Gamma(V)\cong K$ is a field, the norm of $z$ is the product of the norms of its restrictions to the $C_i$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_16.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGmAffine

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open scoped BigOperators
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartNormOver_components {S T : Scheme.{0}} (f : S ⟶ T)
    [IsFinite f] [Flat f] [IsLocallyNoetherian T] (V : T.Etale) [IsAffine V.left]
    {K I : Type} [Field K] [Fintype I] {C : I → Scheme.{0}} {L : I → Type}
    [∀ i, CommRing (L i)]
    (j : ∀ i, C i ⟶ ((smallEtaleBaseChange f).obj V).left)
    (h : IsColimit (Cofan.mk _ j))
    (e : Γ(V.left, ⊤) ≃+* K) (E : ∀ i, Γ(C i, ⊤) ≃+* L i)
    (z : Γ(((smallEtaleBaseChange f).obj V).left, ⊤)) :
    let p : ((smallEtaleBaseChange f).obj V).left ⟶ V.left := pullback.fst V.hom f
    e (chartNormOver f V z) =
      ∏ i, (let φ := (E i).toRingHom.comp ((j i ≫ p).appTop.hom.comp e.symm.toRingHom)
            let : Algebra K (L i) := φ.toAlgebra
            Algebra.norm K (E i ((j i).appTop z))) := by sorry
