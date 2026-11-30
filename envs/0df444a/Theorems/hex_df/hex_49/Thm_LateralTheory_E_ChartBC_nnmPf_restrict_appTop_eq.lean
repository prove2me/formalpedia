-- Prove2me | Theorems.hex_df.hex_49.Thm_LateralTheory_E_ChartBC_nnmPf_restrict_appTop_eq
-- name    : LateralTheory.E.ChartBC_nnmPf.restrict_appTop_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:20.586135+00:00
-- url     : https://prove2.me/theorems/df496996-2be6-5ae4-a966-f643021532c9
-- title:
--   Chart BC nnm Pf: restrict app Top eq
-- statement:
--   The Chart BC nnm Pf construction uses the restrict app Top eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartBCNnmPf.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartBCNnmPf.lean#L33-L40

import Definitions.hex_60.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_ProjectiveLineTwoAffineChartsPolynomialGenerated
import Definitions.hex_88.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_ChartBCNnmPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.GeometricData LateralTheory.E.ProjectiveLineCharts₂
open LateralTheory LateralTheory.E LateralTheory.E.ChartBC_nnmPf

theorem LateralTheory.E.ChartBC_nnmPf.restrict_appTop_eq {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens) :
    Y.presheaf.map (homOfLE (Scheme.Opens.ι_image_top U).le).op ≫ (f ∣_ U).appTop =
      f.app U ≫ X.presheaf.map (homOfLE (Scheme.Opens.ι_image_top (f ⁻¹ᵁ U)).le).op := by sorry
