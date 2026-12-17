-- Prove2me | Theorems.hex_eb.hex_d9.Thm_GlobalTheory_Mean4O_CoverHt_card_emb
-- name    : GlobalTheory.Mean4O.CoverHt.card_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:19:40.115105+00:00
-- url     : https://prove2.me/theorems/ebd978ef-3a37-5cc0-a2f1-47390f2a4059
-- title:
--   Cover Ht: card emb
-- statement:
--   The Cover Ht construction uses the card emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumLifts.lean#L139-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumLifts.lean#L139-L154

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_28.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatValEqValAt
import Definitions.hex_31.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEquationsHeightSum
import Definitions.hex_1f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEmbeddingsCard
import Definitions.hex_73.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointAlgebraic
import Definitions.hex_67.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointsEquivFibre
import Definitions.hex_69.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSectionExtension
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_b0.hex_bd.Thm_GlobalTheory_TrueGeo_ResidueCard_card_emb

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
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CoverHt
variable {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y)

theorem GlobalTheory.Mean4O.CoverHt.card_emb (w : V.G) (hw : IsClosed ({w} : Set V.G)) :
    (Nat.card (V.X.residueField (V.j w) →+* ℂ) : ℝ) =
      Module.finrank ℚ F * (V.π.residueDegree w * Nat.card {y : AlgPt Y // below y.1 = V.π w}) := by sorry
