-- Prove2me | Theorems.hex_f1.hex_3d.Thm_RamanujanPetersson_EtFinite_hcZero_open
-- name    : RamanujanPetersson.EtFinite.hcZero_open
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:59:03.487163+00:00
-- url     : https://prove2.me/theorems/f13d3961-ede6-570b-8a20-9824036100e2
-- title:
--   Vanishing of compactly supported $H^0$ passes to open subschemes: $H^0_c(X, F) = 0$ implies $H^0_c(U, F|_U) = 0$
-- statement:
--   Let $\Lambda$ be a commutative ring and $f_0\colon X_0 \to B$ a morphism of schemes with a compactification $X_0 \xrightarrow{j} Z \xrightarrow{i} P \xrightarrow{\bar f} B$ ($j$ an open immersion, $i$ a closed immersion, $\bar f$ proper, $\bar f \circ i \circ j = f_0$). For a sheaf $F$ of $\Lambda$-modules on the small étale site of $X_0$ set $H^0_c(X_0, F) = \operatorname{Hom}(\Lambda_P, i_* j_! F)$. Let $\iota\colon U \to X_0$ be an open immersion, and give $f_0 \circ \iota\colon U \to B$ the induced compactification $U \xrightarrow{j \circ \iota} Z \xrightarrow{i} P \xrightarrow{\bar f} B$. If $H^0_c(X_0, F) = 0$, then $H^0_c(U, \iota^* F) = 0$.
--
--   (Extension by zero: $(j\iota)_!\, \iota^* F = j_!\, \iota_!\, \iota^* F \to j_! F$ is a monomorphism, and $\operatorname{Hom}(\Lambda_P, i_*(-))$ is left exact.)
--
--   **Formalization Note**: The statement imports the published Definitions files `Definitions.Def_RPLib_FX_EtFinite_004` and `Definitions.Def_RPLib_FX_EtPD2A_004`. Their import closures share a common base and together form a library of étale sheaf theory on schemes built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `Cpt f` = a compactification of `f : X ⟶ B`, i.e. a structure with schemes `P`, `Z`, an open immersion `j : X ⟶ Z`, a closed immersion `i : Z ⟶ P` and a proper `fbar : P ⟶ B` with `j ≫ i ≫ fbar = f`; `openCpt c₀ ι : Cpt (ι ≫ f₀)` = the compactification with the same `P`, `Z`, `i`, `fbar` and with `j := ι ≫ c₀.j`; `pull ι Λ` = the sheaf pullback $\iota^*$ along the induced functor of small étale sites; `HcZero c F` = `Subsingleton (c.Hc Λ Set.univ F 0)`, where `c.Hc Λ Set.univ F 0` is `Abelian.Ext` of degree $0$ from the constant sheaf $\Lambda_P$ to $i_* j_! F$ (`j_!` = the left adjoint `lsh` of the restriction along the open immersion). Schemes are in universe $0$ and $\Lambda : $ `Type`. The statement is not vacuous: for $k$ algebraically closed, $X_0 = \mathbb{A}^1_k \subset \mathbb{P}^1_k \to \operatorname{Spec} k$ and the constant sheaf $F = \Lambda$ the hypothesis holds (a section of $j_!\Lambda$ on the connected $\mathbb{P}^1_k$ vanishes at $\infty$, hence everywhere), and the conclusion then gives $H^0_c(U, \Lambda_U) = 0$ for every open $U \subseteq \mathbb{A}^1_k$.
-- source:
--   SGA 4, Exposé XVII, §5-6 (extension by zero and cohomology with compact support); lemma R27 item (2) (corollary) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_22.hex_c5.Def_RPLib_FX_EtFinite_004
import Definitions.hex_ae.hex_08.Def_RPLib_FX_EtPD2A_004

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPD2A
open RamanujanPetersson.EtFinite

theorem RamanujanPetersson.EtFinite.hcZero_open
    {Λ : Type} [CommRing Λ] {U X₀ B : Scheme.{0}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀)
    (ι : U ⟶ X₀) [IsOpenImmersion ι] (F : EtSh Λ X₀) (h : HcZero c₀ F) :
    HcZero (openCpt c₀ ι) ((pull ι Λ).obj F) := by
  sorry
