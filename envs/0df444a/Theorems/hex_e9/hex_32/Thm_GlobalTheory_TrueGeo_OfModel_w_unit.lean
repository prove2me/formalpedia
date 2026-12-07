-- Prove2me | Theorems.hex_e9.hex_32.Thm_GlobalTheory_TrueGeo_OfModel_w_unit
-- name    : GlobalTheory.TrueGeo.OfModel.w_unit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:39:33.563975+00:00
-- url     : https://prove2.me/theorems/e93298c1-d524-5420-857e-63f5b653e827
-- title:
--   Of Model: w unit
-- statement:
--   The Of Model construction uses the w unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValAtAlgebraMap.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValAtAlgebraMap.lean#L66-L74

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.OfModel
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.OfModel.w_unit {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) {x : e.O} (hx : IsUnit x) : e.w x = 1 := by sorry
