-- Prove2me | Theorems.hex_e0.hex_6e.Thm_WeilConjectures_Etale_exists_triple_dominating_model
-- name    : WeilConjectures.Etale.exists_triple_dominating_model
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:38.095641+00:00
-- url     : https://prove2.me/theorems/e06efc2f-17b7-591b-8d60-71bee8124da5
-- title:
--   Three models of the same map have a common dominating model
-- statement:
--   Let $K$ be a field and $(j_k,p_k)$, $k=1,2,3$, three models of the same $X\to S$ with locally projective proper parts ($p_k$ of finite type over $K$ through $w$, $X$ Noetherian). There are a scheme $T$, an open immersion $u:X\to T$ and proper, locally projective $a_k:T\to P_k$ with $p_1a_1=p_2a_2=p_3a_3$ and each square $a_k\circ u=j_k$ cartesian over $1_X$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Proposition 3.2.6, p. 193; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.4, p. 215. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

theorem WeilConjectures.Etale.exists_triple_dominating_model {K : Type} [Field K] {X P₁ P₂ P₃ S : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j₁ : X ⟶ P₁) [IsOpenImmersion j₁] (p₁ : P₁ ⟶ S) [IsProper p₁]
    (j₂ : X ⟶ P₂) [IsOpenImmersion j₂] (p₂ : P₂ ⟶ S) [IsProper p₂]
    (j₃ : X ⟶ P₃) [IsOpenImmersion j₃] (p₃ : P₃ ⟶ S) [IsProper p₃]
    [LocallyOfFiniteType (p₁ ≫ w)] [LocallyOfFiniteType (p₂ ≫ w)] [LocallyOfFiniteType (p₃ ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp₁ : LocallyProjective K p₁) (hp₂ : LocallyProjective K p₂) (hp₃ : LocallyProjective K p₃)
    (h₁₂ : j₁ ≫ p₁ = j₂ ≫ p₂) (h₂₃ : j₂ ≫ p₂ = j₃ ≫ p₃) :
    ∃ (T : Scheme.{0}) (u : X ⟶ T) (a₁ : T ⟶ P₁) (a₂ : T ⟶ P₂) (a₃ : T ⟶ P₃),
      IsOpenImmersion u ∧ IsProper a₁ ∧ IsProper a₂ ∧ IsProper a₃ ∧
      LocallyProjective K a₁ ∧ LocallyProjective K a₂ ∧ LocallyProjective K a₃ ∧
      a₁ ≫ p₁ = a₂ ≫ p₂ ∧ a₂ ≫ p₂ = a₃ ≫ p₃ ∧
      IsPullback u (𝟙 X) a₁ j₁ ∧ IsPullback u (𝟙 X) a₂ j₂ ∧ IsPullback u (𝟙 X) a₃ j₃ := by sorry
