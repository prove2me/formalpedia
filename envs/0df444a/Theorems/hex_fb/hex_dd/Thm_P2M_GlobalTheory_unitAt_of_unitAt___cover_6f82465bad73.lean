-- Prove2me | Theorems.hex_fb.hex_dd.Thm_P2M_GlobalTheory_unitAt_of_unitAt___cover_6f82465bad73
-- name    : P2M_GlobalTheory_unitAt_of_unitAt___cover_6f82465bad73
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:51:12.610801+00:00
-- url     : https://prove2.me/theorems/fbdd6aba-65bc-51cd-97df-cce57bfc34e8
-- title:
--   P2 M Global Theory unit At of unit At   cover 6f82465bad73: P2 M Global Theory unit At of unit At   cover 6f82465bad73
-- statement:
--   The P2 M Global Theory unit At of unit At   cover 6f82465bad73 construction uses the P2 M Global Theory unit At of unit At   cover 6f82465bad73 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitAtOfCoverUnitAt.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitAtOfCoverUnitAt.lean#L46-L55

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_b2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNorms
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_d2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormShiftRationalMultipleLog
import Definitions.hex_c3.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsZeroOfInvOfNotRegularNormal
import Definitions.hex_e0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverFunctionFieldMapEqStatement
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_cc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfCoverUnitAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
open GlobalTheory

theorem P2M_GlobalTheory_unitAt_of_unitAt___cover_6f82465bad73 : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : GlobalTheory.Mean4O.Cover Y) (g : Y.Fn) (x : Y.X),
    (∀ x' : V.G, V.π x' = x → UnitAt x' (V.φ g)) → UnitAt x g := by sorry

alias «GlobalTheory».«unitAt_of_unitAt_φ_cover» := P2M_GlobalTheory_unitAt_of_unitAt___cover_6f82465bad73
