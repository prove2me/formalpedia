-- Prove2me | Theorems.hex_ea.hex_d4.Thm_GlobalTheory_ShFam_Pad_AdmTest_exists_member
-- name    : GlobalTheory.ShFam.Pad.AdmTest.exists_member
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:36.274795+00:00
-- url     : https://prove2.me/theorems/ead4a54d-25c3-52b6-aad3-08d9ee954d24
-- title:
--   Adm Test: exists member
-- statement:
--   The Adm Test construction uses the exists member property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteTwistingNotIsGenerator.lean#L85-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteTwistingNotIsGenerator.lean#L85-L106

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationLtOneOfInvNotMem
import Definitions.hex_e3.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteTwistingNotIsGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.AdmTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.ShFam.Pad.AdmTest.exists_member {Z : Mdl Y i₀} (L : FinLB Z.X) (y : Z.Pt) : ∃ i, ⊤ ≤ y.z ⁻¹ᵁ L.U i := by sorry
