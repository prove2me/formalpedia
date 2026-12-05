-- Prove2me | Theorems.hex_db.hex_e9.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_reduction_forget_support
-- name    : WeilConjectures.CurveTrace.Nonreduced.q2_reduction_forget_support
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:50.844323+00:00
-- url     : https://prove2.me/theorems/dbe9183a-6cd6-5eda-bff0-98432c0d0f62
-- title:
--   Forgetting supports commutes with restriction to the reduction
-- statement:
--   Let $k$ be algebraically closed, $j:X\to P$ an open immersion, $p:P\to\operatorname{Spec}k$, $n\ge1$ invertible. For $z\in H^2(P,j_!\mu_n)$, the restriction to $P_{\mathrm{red}}$ of `forgetSupport j n z` equals forgetting supports along $X_{\mathrm{red}}\to P_{\mathrm{red}}$ of `reductionRestriction j n z`.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3–1.1.4, pp. 306–307. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.q2_reduction_forget_support {k : Type} [Field k] [IsAlgClosed k]
    {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    [IsIso (muRestriction j n)] [IsIso (muRestriction (reducedOpenMap j) n)]
    (z : HcTwo j n) :
    pullbackCoeff (reductionInclusion P) (betaMu (reductionInclusion P) n) 2
        (forgetSupport j n z) =
      forgetSupport (reducedOpenMap j) n (reductionRestriction j n z) := by sorry
