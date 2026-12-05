-- Prove2me | Theorems.hex_f6.hex_fa.Thm_WeilConjectures_Etale_shriekBaseChange_openCounit_comp
-- name    : WeilConjectures.Etale.shriekBaseChange_openCounit_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:32.027608+00:00
-- url     : https://prove2.me/theorems/f6fa5b1f-4245-5cb3-b25a-82540efde681
-- title:
--   Base change of the composite model $\sigma'\circ k$ through the counit
-- statement:
--   For open immersions $\sigma':W\to X$, $k:X\to P$, $k':W\to P'$ and $v:P'\to P$ with cartesian squares $W=X\times_PP'$ and $W=W\times_PP'$ (for $\sigma'\circ k$), and an abelian group $\Lambda$, the base change along $v$ of $(\sigma'\circ k)_!\Lambda_W\cong k_!\sigma'_!\Lambda_W\to k_!\Lambda_X$ (counit), followed by the cartesian identification for $k$, equals the cartesian identification for $\sigma'\circ k$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Restriction of the trace of affine space to an open section”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Theorem 6.2.3 (Var 2, Var 3), p. 263; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 e), (2.9.2)–(2.9.3) and proof, p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
local notation "PB" => smallEtalePullback
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.shriekBaseChange_openCounit_comp {W X P P' : Scheme.{0}} (σ' : W ⟶ X) [IsOpenImmersion σ'] (k : X ⟶ P) [IsOpenImmersion k]
    (k' : W ⟶ P') [IsOpenImmersion k'] (v : P' ⟶ P) (hJσ : IsPullback σ' k' k v)
    (hJ' : IsPullback (𝟙 W) k' (σ' ≫ k) v) (Λ : Ab.{1}) :
    (PB v).map ((shriekCompIso σ' k).hom.app (const W Λ) ≫ (shriek k).map ((openCounitConst σ').app Λ)) ≫
        (shriekCartesianIso k v σ' k' hJσ).hom.app (const X Λ) ≫ (shriek k').map (constIso σ' Λ).hom =
      (shriekCartesianIso (σ' ≫ k) v (𝟙 W) k' hJ').hom.app (const W Λ) ≫
        (shriek k').map (constIso (𝟙 W) Λ).hom := by sorry
