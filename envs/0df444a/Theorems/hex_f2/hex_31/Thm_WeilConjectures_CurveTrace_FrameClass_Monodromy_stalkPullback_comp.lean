-- Prove2me | Theorems.hex_f2.hex_31.Thm_WeilConjectures_CurveTrace_FrameClass_Monodromy_stalkPullback_comp
-- name    : WeilConjectures.CurveTrace.FrameClass.Monodromy.stalkPullback_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:25.980306+00:00
-- url     : https://prove2.me/theorems/f231d23b-9042-5060-9cf3-abf4220872cd
-- title:
--   Stalks of pullbacks along a composite
-- statement:
--   For $f:Y\to X$, $g:Z\to Y$ (universe $0$), a geometric point $s$ of $Z$ with separably closed field and $F$ on $X_{ét}$: the stalk isomorphism $((g\circ f)\ldots)$ for $(f\circ g)^{*}F$ at $s$, composed with $(f\circ g)^{*}\cong g^{*}f^{*}$, is the stalk isomorphism for $f$ at $g\circ s$ followed by that for $g$ at $s$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]
variable {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
  (s : Spec (.of Ω) ⟶ Z) (F : SmallEtaleAbelianSheaf X)

theorem WeilConjectures.CurveTrace.FrameClass.Monodromy.stalkPullback_comp :
    eqToHom (congrArg (fun q => (Scheme.pointSmallEtale q).sheafFiber.obj F) (Category.assoc s g f)) ≫
      (sheafFiberPullbackIso (g ≫ f) s).hom.app F ≫
        (Scheme.pointSmallEtale s).sheafFiber.map ((smallEtalePullbackComp g f).hom.app F) =
    (sheafFiberPullbackIso f (s ≫ g)).hom.app F ≫
      (sheafFiberPullbackIso g s).hom.app ((smallEtalePullback f).obj F) := by sorry
