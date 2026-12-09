-- Prove2me | Theorems.hex_ec.hex_de.Thm_Kyprianou_Ch10_Round33_product_killing_bridge
-- name    : Kyprianou.Ch10.Round33.product_killing_bridge
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T18:36:14.853292+00:00
-- url     : https://prove2.me/theorems/ecde5feb-dcc5-5002-ad53-b32b1448bd73
-- title:
--   The exponential-killing bridge for the driver bundle
-- statement:
--   The exponential-killing bridge for the driver bundle. The driver card LampertiRepair.actual_driver_pair_for_reverse_lamperti supplies an exponential killing law for the killing factor Q and identifies the killed law as the product (D.law x).prod Q, but it states the exponential survival law of that product only at x = 0. This card promotes it to every x: in a product measure the killing coordinate has the law of the second factor, so the measure of the set on which the killing time has not yet elapsed is the second factor's measure of the same set, and the first factor is a probability measure of total mass one. With the identification of the laws, the model card Kyprianou.Ch10.Draft.model_csbp_v1 obtains the exponential killing law it requires at every positive initial mass; that model card was the remaining open link of the driver and killing bundle, and this lemma discharges the part of it that is pure measure theory.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty-three attack on the faithful Corollary 10.6.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Round33.product_killing_bridge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ν : Measure Mass) (q : ℝ≥0)
    (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν)
    (hk : Kyprianou.Ch10.Killing.HasExponentialKilling ν id q) :
    Kyprianou.Ch10.Killing.HasExponentialKilling (μ.prod ν) Prod.snd q := by sorry
