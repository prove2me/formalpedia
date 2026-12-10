-- Prove2me | Theorems.hex_db.hex_a8.Thm_P2M_GlobalTheory_CtrFil_fil_succ_le__064ce57fd2ea
-- name    : P2M_GlobalTheory_CtrFil_fil_succ_le__064ce57fd2ea
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:28:54.055847+00:00
-- url     : https://prove2.me/theorems/dba862af-280b-5812-9f45-382d7dd05d63
-- title:
--   P2 M Global Theory Ctr Fil fil succ le  064ce57fd2ea: P2 M Global Theory Ctr Fil fil succ le  064ce57fd2ea
-- statement:
--   The P2 M Global Theory Ctr Fil fil succ le  064ce57fd2ea construction uses the P2 M Global Theory Ctr Fil fil succ le  064ce57fd2ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L74-L75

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

theorem P2M_GlobalTheory_CtrFil_fil_succ_le__064ce57fd2ea (n : ℕ) : fil δ (n + 1) ≤ fil δ n := by sorry

alias «GlobalTheory».«CtrFil».«fil_succ_le'» := P2M_GlobalTheory_CtrFil_fil_succ_le__064ce57fd2ea
