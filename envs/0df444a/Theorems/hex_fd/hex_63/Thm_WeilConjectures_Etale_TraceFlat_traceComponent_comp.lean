-- Prove2me | Theorems.hex_fd.hex_63.Thm_WeilConjectures_Etale_TraceFlat_traceComponent_comp
-- name    : WeilConjectures.Etale.TraceFlat.traceComponent_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:16.157931+00:00
-- url     : https://prove2.me/theorems/fd634629-4f9f-561c-8d98-d5c61feb9c0d
-- title:
--   Stalk trace components of a composite
-- statement:
--   For $f:X\to Y$, $g:Y\to Z$ (universe $0$), a geometric point $s$ of $Z$ and a fibre point $t$ of $g\circ f$, the component at $t$ of the stalk of $(g\circ f)_*(g\circ f)^{*}F$ is the component at $f\circ t$ for $g$ composed with the component at $t$ for $f$ (after the comparison isomorphisms of pullbacks and pushforwards of composites).
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for pullback, pushforward and points of the small étale site; they are expanded in this text.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "pt" => Scheme.pointSmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.traceComponent_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Z)
    (t : FibPt (f ≫ g) s) (F : SmallEtaleAbelianSheaf Z) :
    let u : FibPt g s := ⟨t.val ≫ f, (Category.assoc _ _ _).trans t.property⟩
    let w : FibPt f u.val := ⟨t.val, rfl⟩
    let H := (PB g).obj F
    let G := (PB f).obj H
    (pt s).sheafFiber.map
        ((PF (f ≫ g)).map ((smallEtalePullbackComp f g).hom.app F) ≫
          (smallEtalePushforwardComp f g).inv.app G) ≫
      stalkMap g s ((PF f).obj G) u ≫ traceComponent f u.val H w ≫
        (componentIso g s F u).hom =
    traceComponent (f ≫ g) s F t := by sorry
