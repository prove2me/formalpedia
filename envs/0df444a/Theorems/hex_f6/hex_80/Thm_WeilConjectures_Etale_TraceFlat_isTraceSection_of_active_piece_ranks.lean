-- Prove2me | Theorems.hex_f6.hex_80.Thm_WeilConjectures_Etale_TraceFlat_isTraceSection_of_active_piece_ranks
-- name    : WeilConjectures.Etale.TraceFlat.isTraceSection_of_active_piece_ranks
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:57.259828+00:00
-- url     : https://prove2.me/theorems/f680386e-10fa-5259-ba99-f33c258eb2ba
-- title:
--   Trace sections from a disjoint cover by pieces of constant degree
-- statement:
--   Let $f:X\to Y$ be a finite morphism of schemes (universe $0$), $F$ an abelian sheaf on $Y_{ét}$. Let $V$ be an étale $Y$-object, $V\times_YX$ its base change with projection $p$ to $V$, and $P_j\to V\times_YX$ ($j$ in a finite set) open immersions with pairwise disjoint images covering $V\times_YX$. Let $a$ be a section of $f_*f^{*}F$ over $V$ and $b_j$ sections of $F$ over $V$ such that $a$ and the unit image of $b_j$ agree on $P_j$. If for each $j$ either $b_j=0$, or $P_j\to V$ is flat of constant degree $d_j$, then $a$ and $\sum_jd_j\,b_j$ form a trace section. (A section $a$ of $f_*f^{*}F$ over $V$ and a section $b$ of $F$ over $V$ form a trace section when, at every geometric point $s$ with algebraically closed field, the germ of $b$ is the weighted sum over the fibre points $t$ over $s$ of the components of the germ of $a$.)
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for $f^{*}F$, $f_*f^{*}F$, $V\times_YX$ and its projection to $V$; they are expanded in this text.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank
import Definitions.hex_05.hex_4e.Def_WeilConjectures_Etale_TraceFlatGluing
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk
import Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (F : SmallEtaleAbelianSheaf Y) (V : Y.Etale)
local notation "G" => Functor.obj (smallEtalePullback f) F
local notation "H" => Functor.obj (smallEtalePushforward f) G
local notation "Z" => Functor.obj (smallEtaleBaseChange f) V
local notation "p" => pullback.fst V.hom f
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.isTraceSection_of_active_piece_ranks {I : Type*} [Finite I]
    {P : I → X.Etale} (i : ∀ j, P j ⟶ (Z))
    (hi : ∀ j, IsOpenImmersion (i j).left)
    (hc : ⋃ j, Set.range (i j).left = Set.univ)
    (hd : ∀ j k, j ≠ k → Disjoint (Set.range (i j).left) (Set.range (i k).left))
    (d : I → ℕ)
    (a : ToType ((H).obj.obj (op V))) (b : I → ToType (F.obj.obj (op V)))
    (hr : ∀ j, b j = 0 ∨ (Flat ((i j).left ≫ p) ∧
      ∀ y : V.left, ((i j).left ≫ p).finrank y = d j))
    (ha : ∀ j, (G).obj.map (i j).op a = (G).obj.map (i j).op
      (((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app (op V) (b j))) :
    IsTraceSection f F a (∑ᶠ j, d j • b j) := by sorry
