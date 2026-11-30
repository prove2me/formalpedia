-- Prove2me | Theorems.hex_e6.hex_5d.Thm_LateralTheory_EtaleFoundations_etale_first_chern_cochain_closed_of_degree_parts
-- name    : LateralTheory.EtaleFoundations.etale_first_chern_cochain_closed_of_degree_parts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:52.505985+00:00
-- url     : https://prove2.me/theorems/e65dae7e-3e6c-5672-b0f5-59f3c6ea4848
-- title:
--   Etale Foundations: etale first chern cochain closed of degree parts
-- statement:
--   The Etale Foundations construction uses the etale first chern cochain closed of degree parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleFirstChernCochainCoboundaryVanishesSimplexD.lean#L26-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleFirstChernCochainCoboundaryVanishesSimplexD.lean#L26-L46

import Definitions.hex_2a.hex_fd.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleKummerChernClassCochainOfDegreeValues
import Definitions.hex_90.hex_21.Def_Development_EtaleCohomology_TateTwists_EtaleFirstChernCochainCoboundaryVanishesSimplexD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etale_first_chern_cochain_closed_of_degree_parts (hd : EvDelta) (hx : cx_ext) (hr : res_neg) (h1 : EtaleFirstChernCochainCoboundaryVanishesSimplexDegreeOne) (h2 : EtaleFirstChernCochainCoboundaryVanishesSimplexDegreeTwo) (h3 : EtaleFirstChernCochainCoboundaryVanishesSimplexDegreeThree) :
    EtaleKummerChernClassCochainIsCocycle := by sorry
