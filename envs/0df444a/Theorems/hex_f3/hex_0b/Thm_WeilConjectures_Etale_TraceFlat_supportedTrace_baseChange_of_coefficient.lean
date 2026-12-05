-- Prove2me | Theorems.hex_f3.hex_0b.Thm_WeilConjectures_Etale_TraceFlat_supportedTrace_baseChange_of_coefficient
-- name    : WeilConjectures.Etale.TraceFlat.supportedTrace_baseChange_of_coefficient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:34:17.820237+00:00
-- url     : https://prove2.me/theorems/f30bb1d4-d302-56ac-b987-90a09e7c0893
-- title:
--   The supported trace commutes with base change
-- statement:
--   For cartesian squares $U'=U\times_PP'$ and $P'=P\times_YY'$ with open immersions $j$, $j'$, finite $p$, $p'$ and $p\circ j$, $p'\circ j'$ flat of finite presentation (universe $0$), $F$ on $Y_{ét}$, and a map $c:i^{*}j_!(p\circ j)^{*}F\to j'_!(p'\circ j')^{*}v^{*}F$ compatible with forgetting support: $v^{*}$ of the supported trace of $(j,p)$ equals the base change map, followed by $p'_*c$ and the supported trace of $(j',p')$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for the sheaves and maps named here; they are expanded in this text.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Mathlib
import Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
  {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
  (F : SmallEtaleAbelianSheaf Y)
local notation "D" => (Functor.obj (PB (j ≫ p) ⋙ shriek j) F)
local notation "D'" => (Functor.obj (PB (j' ≫ p') ⋙ shriek j') (Functor.obj (PB v) F))
variable [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
  [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.supportedTrace_baseChange_of_coefficient
    (c : (PB i).obj D ⟶ D')
    (hforget : (PB i).map ((forgetSupport j p).app F) ≫ (sqPullIso p v p' i hP.w.symm).hom.app F =
      c ≫
        (forgetSupport j' p').app ((PB v).obj F)) :
    (PB v).map ((supportedTrace j p).app F) =
      (bcMap hP).app D ≫ (PF p').map (c) ≫
        (supportedTrace j' p').app ((PB v).obj F) := by sorry
