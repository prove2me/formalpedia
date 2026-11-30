-- Prove2me | Theorems.hex_e3.hex_03.Thm_LateralTheory_E_ChartBC_nnmPf_snd_eq
-- name    : LateralTheory.E.ChartBC_nnmPf.snd_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:21.825594+00:00
-- url     : https://prove2.me/theorems/e3035f60-c181-5297-b056-a6b0e11e7c03
-- title:
--   Chart BC nnm Pf: snd eq
-- statement:
--   The Chart BC nnm Pf construction uses the snd eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartBCNnmPf.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartBCNnmPf.lean#L42-L46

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

theorem LateralTheory.E.ChartBC_nnmPf.snd_eq {A : Type} [CommRing A] {L : Scheme.{0}} (l : L ⟶ Spec (CommRingCat.of A)) (V : L.Opens) :
    (V.ι ≫ l).appTop = l.appLE ⊤ V le_top ≫ L.presheaf.map (homOfLE (Scheme.Opens.ι_image_top V).le).op := by sorry
