-- Prove2me | Theorems.hex_df.hex_bd.Thm_N25_canonicalProjScalarSection25
-- name    : N25.canonicalProjScalarSection25
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:31:46.444199+00:00
-- url     : https://prove2.me/theorems/dfbdbd94-2892-4794-970d-d7797176c74a
-- title:
--   The scalar section on every basic Proj open agrees with the structure morphism
-- statement:
--   Let $K$ be a field, let $R=\bigoplus_{n≥0}R_n$ be the canonical cone ring, and let $f∈R_m$ be homogeneous of positive degree $m>0$. On the basic open $D_+(f)⊆\operatorname{Proj}(R)$, let $λ_f:K→(R_f)_0$ be the scalar map into the degree-zero localization and let $s_f:\operatorname{Spec}((R_f)_0)→D_+(f)$ be the canonical Proj chart section. Then $$s_f∘\operatorname{Spec}(λ_f)=π|_{D_+(f)},$$ after the standard identification $\operatorname{Spec}(K)≅\operatorname{Spec}(R_0)$. This compatibility lets the local chart morphisms glue to the global structure map. Formalization note: the displayed equality includes the library’s canonical global-section isomorphism and restriction maps.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Definitions.hex_99.hex_e7.Def_N25_CanonicalProjectiveCharts
import Definitions.hex_d0.hex_62.Def_N25_CanonicalChartDehomogenization
import Definitions.hex_c7.hex_70.Def_N25_CanonicalProjectivePrincipalOpen
import Definitions.hex_b0.hex_09.Def_N25_UnitPlaneFieldPointLiftOverField
import Definitions.hex_bd.hex_16.Def_N25_CanonicalOpenChart
import Definitions.hex_c7.hex_cb.Def_N25_UnitPlaneAlgebraOverRing
import Definitions.hex_7f.hex_07.Def_N25_BirationalIdentities
import Definitions.hex_b7.hex_a3.Def_N25_CanonicalOpenAlgebraOverRing
import Definitions.hex_e5.hex_6a.Def_N25_CanonicalPrincipalOpenChart

universe u
open N25
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable (K : Type u) [Field K]

theorem N25.canonicalProjScalarSection25 (f : CanonicalConeRing25 K) {m : ℕ}
    (hf : f ∈ canonicalConePiece25 K m) (hm : 0 < m) :
    CommRingCat.ofHom ((fromZeroRingHom (canonicalConePiece25 K) (Submonoid.powers f)).comp
      (algebraMap K (canonicalConePiece25 K 0))) ≫
        Proj.awayToSection (canonicalConePiece25 K) f =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (canonicalProjectiveCurveToSpec25 K).appLE ⊤ (Proj.basicOpen (canonicalConePiece25 K) f) le_top := by sorry
