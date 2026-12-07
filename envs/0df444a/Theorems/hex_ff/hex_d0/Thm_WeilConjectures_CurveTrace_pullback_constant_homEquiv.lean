-- Prove2me | Theorems.hex_ff.hex_d0.Thm_WeilConjectures_CurveTrace_pullback_constant_homEquiv
-- name    : WeilConjectures.CurveTrace.pullback_constant_homEquiv
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:02.256247+00:00
-- url     : https://prove2.me/theorems/ffd05442-ec74-5347-a4db-922b17b8ed95
-- title:
--   Global sections of a pullback from a map out of a constant sheaf
-- statement:
--   For $f:X\to Y$ (universe $0$), an abelian group $A$ and $x:\underline A\to F$: the adjoint of $f^{*}x$ (through $\underline A\cong f^{*}\underline A$) is the adjoint of $x$ followed by the unit $F\to f_*f^{*}F$ on the final object and $\Gamma(Y,f_*-)\cong\Gamma(X,-)$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  (A : Ab.{1}) (F : SmallEtaleAbelianSheaf Y) (x : const Y A ⟶ F)

theorem WeilConjectures.CurveTrace.pullback_constant_homEquiv :
    (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal).homEquiv A
      ((smallEtalePullback f).obj F) ((constIso f A).inv ≫ (smallEtalePullback f).map x) =
    (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal).homEquiv A F x ≫
      ((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app
        (op (⊤_ SmallEtaleSite Y)) ≫
      (smallEtalePushforwardTerminalSectionsIso f).hom.app ((smallEtalePullback f).obj F) := by sorry
