-- Prove2me | Theorems.hex_f7.hex_2c.Thm_GreedyUniformity_greedyOutput_mixedSpiderCenter_iff
-- name    : GreedyUniformity.greedyOutput_mixedSpiderCenter_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:07:06.643159+00:00
-- url     : https://prove2.me/theorems/f72cf73d-5ebc-51f6-ae2e-c3bf754dee9c
-- title:
--   Greedy Uniformity: greedy Output mixed Spider Center iff
-- statement:
--   Greedy-output form of the centre order certificate.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderCertificate.lean#L138-L144
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderCertificate.lean#L138-L144

module
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.greedyOutput_mixedSpiderCenter_iff
    {order : List (MixedSpiderVertex k l)} (horder : IsVertexOrder order) :
    greedyOutput (mixedSpider k l) order =
        mixedSpiderCenterSet k l ↔
      MixedSpiderCenterOrderCertificate order := by sorry
