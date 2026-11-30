-- Prove2me | Theorems.hex_de.hex_7c.Thm_GlobalTheory_GaugeEx_ProdTransport_map_lrAct
-- name    : GlobalTheory.GaugeEx.ProdTransport.map_lrAct
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:13:42.497942+00:00
-- url     : https://prove2.me/theorems/de7c534f-d8e5-51dc-95bd-14cedf0fba58
-- title:
--   Prod Transport: map lr Act
-- statement:
--   The Prod Transport construction uses the map lr Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsRestrictedProductTupleMeasureMapLeftRightActio.lean#L148-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsRestrictedProductTupleMeasureMapLeftRightActio.lean#L148-L152

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRestrictedProductTupleMeasureMapLeftRightActio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.ProdTransport
variable {S : Type} [CommRing S] {n M : ℕ}

theorem GlobalTheory.GaugeEx.ProdTransport.map_lrAct {S' : Type} [CommRing S'] (φ : S →+* S') (g : Matrix (Fin M) (Fin M) S)
    (γ : Matrix (Fin n) (Fin n) S) (X : Fin n → Fin M → S) :
    (fun a i => φ (lrAct g γ X a i)) = lrAct (g.map φ) (γ.map φ) fun a i => φ (X a i) := by sorry
