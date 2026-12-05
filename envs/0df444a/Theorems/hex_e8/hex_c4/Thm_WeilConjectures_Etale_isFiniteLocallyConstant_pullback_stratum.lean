-- Prove2me | Theorems.hex_e8.hex_c4.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_pullback_stratum
-- name    : WeilConjectures.Etale.isFiniteLocallyConstant_pullback_stratum
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:42:26.170463+00:00
-- url     : https://prove2.me/theorems/e8c49fdd-4311-5a0b-a38d-9fd46c518c3d
-- title:
--   Pulling back a stratification along which a sheaf is finite locally constant preserves this property on the pulled-back strata
-- statement:
--   Let $X$ be a scheme with a constructible étale stratification $S$ (strata $S_i\to X$) and $F$ an abelian sheaf on $X_{\mathrm{et}}$ whose restriction to every stratum is finite locally constant. For a morphism $q:Y\to X$ and the pulled-back stratification $q^*S$ of $Y$, the restriction of $q^*F$ to every stratum of $q^*S$ is finite locally constant.
-- source:
--   Auxiliary lemma of this formalization (standard étale cohomology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
universe u
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.isFiniteLocallyConstant_pullback_stratum {X Y : Scheme.{u}}
    {F : SmallEtaleAbelianSheaf X} (q : Y ⟶ X) (S : ConstructibleEtaleStratification X)
    (hS : ∀ i : S.ι, IsFiniteLocallyConstant ((smallEtalePullback (S.map i)).obj F))
    (i : (S.pullback q).ι) :
    IsFiniteLocallyConstant
      ((smallEtalePullback ((S.pullback q).map i)).obj ((smallEtalePullback q).obj F)) := by sorry
