-- Prove2me | Theorems.hex_e4.hex_14.Thm_P2M_GlobalTheory_CtrFil_lie_apply__98a62f4f4813
-- name    : P2M_GlobalTheory_CtrFil_lie_apply__98a62f4f4813
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:13:18.289367+00:00
-- url     : https://prove2.me/theorems/e4147747-ddc9-5233-b7b9-c5765eebd571
-- title:
--   P2 M Global Theory Ctr Fil lie apply  98a62f4f4813: P2 M Global Theory Ctr Fil lie apply  98a62f4f4813
-- statement:
--   The P2 M Global Theory Ctr Fil lie apply  98a62f4f4813 construction uses the P2 M Global Theory Ctr Fil lie apply  98a62f4f4813 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L59-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L59-L59

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_99.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDividedPowerFiltrationSuccLeStatement
import Definitions.hex_94.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContractionLieDerivativeDivPowerCompatFiltration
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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.CtrFil
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {J : Ideal B} (δ : DividedPowers J)
  (v : Derivation R B B)

theorem P2M_GlobalTheory_CtrFil_lie_apply__98a62f4f4813 (x : DR R B) : lie v x = dDR R B (ctr v x) + ctr v (dDR R B x) := by sorry

alias «GlobalTheory».«CtrFil».«lie_apply'» := P2M_GlobalTheory_CtrFil_lie_apply__98a62f4f4813
