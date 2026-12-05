-- Prove2me | Theorems.hex_ef.hex_3a.Thm_WeilConjectures_CurveTrace_Nonreduced_normalized_multidegree_bijective_of_dense_open
-- name    : WeilConjectures.CurveTrace.Nonreduced.normalized_multidegree_bijective_of_dense_open
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:31:06.028661+00:00
-- url     : https://prove2.me/theorems/ef3ab977-ee57-5da4-899d-7890168a0810
-- title:
--   The multidegree is bijective when the comparison is an isomorphism on a dense open subset
-- statement:
--   Let $k$ be algebraically closed, $j:X\to P$ an open immersion of dense image, $p$ proper with $pj$ of relative dimension $1$, $N$ normalized components (finitely many components), $U\subset P_{\mathrm{red}}$ a dense open and $n\ge1$ invertible. If $(\beta_a)_a$ restricted to $U$ is an isomorphism, then the multidegree $H^2(P_{\mathrm{red}},\mu_n)\to(\mathbb Z/n)^{\text{components}}$ is bijective.
--   `NormalizedComponents j p` is a choice, for each irreducible component $i$ of $X$, of an integral curve $N_i$ with a finite map $N_i\to P_{\mathrm{red}}$ (its normalization); `betaMu (N.map i) n` is the comparison $\mu_{P_{\mathrm{red}},n}\to(N_i\to P_{\mathrm{red}})_*\mu_{N_i,n}$ and `componentDegree` the resulting degree $H^2(P_{\mathrm{red}},\mu_n)\to H^2(N_i,\mu_n)\cong\mathbb Z/n$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. IX, Corollary 4.7, p. 24; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.1–1.1.3.2, p. 306; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.92.2 (tag 095U), p. 187. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Mathlib
import Definitions.hex_f3.hex_9b.Def_AlgebraicGeometry_Scheme_Hom_EventualRelativeDimension

open WeilConjectures WeilConjectures.CurveTrace WeilConjectures.Etale
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.CurveCd

theorem WeilConjectures.CurveTrace.Nonreduced.normalized_multidegree_bijective_of_dense_open
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    [IsOpenImmersion j] {p : P ⟶ Spec (.of k)} [IsProper p]
    (N : NormalizedComponents j p) [Fintype (irreducibleComponents X)]
    (hDense : DenseRange j) (hCurve : (j ≫ p).HasRelativeDimension 1)
    (U : (reduction P).Opens) (hU : Dense (U : Set (reduction P)))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (h : IsIso ((restr U.ι).map (biproduct.lift (fun a => betaMu (N.map a) n)))) :
    Function.Bijective (AddMonoidHom.pi (fun a => componentDegree N n hn a)) := by sorry
