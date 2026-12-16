-- Prove2me | Theorems.hex_ef.hex_62.Thm_GlobalTheory_LocM_CommonMod_map_mem_opn
-- name    : GlobalTheory.LocM.CommonMod.map_mem_opn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:17:07.042019+00:00
-- url     : https://prove2.me/theorems/ef621c57-a489-5d02-b9c3-7f73d4f5e6ae
-- title:
--   Common Mod: map mem opn
-- statement:
--   The Common Mod construction uses the map mem opn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCommonModOfIsDiag.lean#L113-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCommonModOfIsDiag.lean#L113-L119

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_1a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransitionUniqueAndPoints
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_64.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfIsProperOfExistsUniqueFieldPointOfIsInteg
import Definitions.hex_79.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsTrans
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtValuationSubring
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CorrespondenceDiagonalStatement
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.LocM.MapComp
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.CommonMod
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.LocM.CommonMod.map_mem_opn {M Z : Mdl Y i₀} {f : M.X ⟶ Z.X} (hf : IsMap M Z f) {x : M.X} (hx : x ∈ M.opn) : f x ∈ Z.opn := by sorry
