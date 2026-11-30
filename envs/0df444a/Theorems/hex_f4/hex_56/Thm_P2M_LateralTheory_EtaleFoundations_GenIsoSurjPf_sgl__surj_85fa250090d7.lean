-- Prove2me | Theorems.hex_f4.hex_56.Thm_P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_sgl__surj_85fa250090d7
-- name    : P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_sgl__surj_85fa250090d7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:31:40.764489+00:00
-- url     : https://prove2.me/theorems/f4564948-00ad-5789-8b70-7b907c9b24ed
-- title:
--   P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf sgl  surj 85fa250090d7: P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf sgl  surj 85fa250090d7
-- statement:
--   The P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf sgl  surj 85fa250090d7 construction uses the P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf sgl  surj 85fa250090d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingSectionsLocallyFiniteSums.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingSectionsLocallyFiniteSums.lean#L88-L93

import Definitions.hex_1c.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorMapIsIsoOfInjSurj
import Definitions.hex_56.hex_59.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingSectionsLocallyFiniteSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.GenIsoSurjPf
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_sgl__surj_85fa250090d7 (F : Shv R) {U : Scheme.{0}} (y : Sec ((sgl F).X 0) U) : ∃ a : Sec F U, Sec.map (sglι F) a = y := by sorry

alias «LateralTheory».«EtaleFoundations».«GenIsoSurjPf».«sglι_surj» := P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_sgl__surj_85fa250090d7
