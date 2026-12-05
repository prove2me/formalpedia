-- Prove2me | Theorems.hex_e5.hex_95.Thm_WeilConjectures_PoincareDuality_constLam_transported_inputs
-- name    : WeilConjectures.PoincareDuality.constLam_transported_inputs
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:11:37.953394+00:00
-- url     : https://prove2.me/theorems/e595078a-0de0-5b68-b1fb-cbfd268b5008
-- title:
--   Duality inputs transported along a finite étale cover
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $i:Z\to X$ a closed subscheme with open complement $U$ and $j:U\to X$, $\ell$ a prime invertible in $K$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $\mathbb Q_\ell/\mathbb Z_\ell$ the coefficient group of the trace. For a finite map $f:X''\to X$ of smooth proper curves, étale and finite over $U$, the duality statements for finite locally constant $\ell$-torsion sheaves on the preimage of $U$ transport to the corresponding statements for their pushforwards to $U$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_21.hex_d6.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy2
import Definitions.hex_0f.hex_16.Def_WeilConjectures_PoincareDuality_FiniteEtalePushHeavy3
import Mathlib

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]
include c

theorem WeilConjectures.PoincareDuality.constLam_transported_inputs (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    {X'' : Scheme.{0}} [IsIntegral X''] (c'' : X'' ⟶ Spec (.of K)) [IsProper c'']
    [SmoothOfRelativeDimension 1 c''] (f : X'' ⟶ Cb) [IsFinite f] (hfc : f ≫ c = c'')
    [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]
    (ν : ℕ) :
    (∀ G : SmallEtaleAbelianSheaf (openCompl (pullback.fst f i)).toScheme,
      IsFiniteLocallyConstant G → (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) →
      ∀ r (h : r + 0 = 2 * 1), Function.Bijective (dualMap ℓ (pullback.fst f i) 1
        (FinPush.trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _) (2 * 1) Tr.toAddMonoidHom)
        G r 0 h)) ∧
    (Finite (SmallEtaleCohomology X'' ((shriek (jCompl (pullback.fst f i))).obj
        (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν))) 1 →+ QlZl ℓ) ∧
      Nat.card (SmallEtaleCohomology X'' ((shriek (jCompl (pullback.fst f i))).obj
        (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν))) 1 →+ QlZl ℓ) ≤
        Nat.card (Ext (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν))
          (qSh ℓ (openCompl (pullback.fst f i)).toScheme) 1)) ∧
    (∀ r (h : r + 2 = 2 * 1), Function.Bijective (dualMap ℓ (pullback.fst f i) 1
        (FinPush.trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _) (2 * 1) Tr.toAddMonoidHom)
        (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν)) r 2 h)) := by sorry
