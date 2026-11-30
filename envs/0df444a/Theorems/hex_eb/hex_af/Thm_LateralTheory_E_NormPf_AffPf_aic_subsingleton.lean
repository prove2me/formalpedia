-- Prove2me | Theorems.hex_eb.hex_af.Thm_LateralTheory_E_NormPf_AffPf_aic_subsingleton
-- name    : LateralTheory.E.NormPf.AffPf.aic_subsingleton
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:05:44.895124+00:00
-- url     : https://prove2.me/theorems/ebaf98b4-b0de-5a00-a2c6-678d65097d95
-- title:
--   Aff Pf: aic subsingleton
-- statement:
--   The Aff Pf construction uses the aic subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/AicSubsingleton.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/AicSubsingleton.lean#L33-L34

import Definitions.hex_97.hex_ce.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_NormAICOf
import Definitions.hex_91.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_AicSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.NormPf LateralTheory.E.NormPf.AffPf

theorem LateralTheory.E.NormPf.AffPf.aic_subsingleton (R : Type) [CommRing R] [Subsingleton R] : GlobalTheory.EtC.AIC R := by sorry
