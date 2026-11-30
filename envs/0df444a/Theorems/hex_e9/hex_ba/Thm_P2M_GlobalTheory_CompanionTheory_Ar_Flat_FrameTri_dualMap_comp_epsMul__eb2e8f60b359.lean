-- Prove2me | Theorems.hex_e9.hex_ba.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrameTri_dualMap_comp_epsMul__eb2e8f60b359
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrameTri_dualMap_comp_epsMul__eb2e8f60b359
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:26:37.368105+00:00
-- url     : https://prove2.me/theorems/e9ba8b8f-9dea-5d66-bf3f-088bd04d5250
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Frame Tri dual Map comp eps Mul  eb2e8f60b359: P2 M Global Theory Companion Theory Ar Flat Frame Tri dual Map comp eps Mul  eb2e8f60b359
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Frame Tri dual Map comp eps Mul  eb2e8f60b359 construction uses the P2 M Global Theory Companion Theory Ar Flat Frame Tri dual Map comp eps Mul  eb2e8f60b359 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameBorelChangeVectors.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameBorelChangeVectors.lean#L25-L29

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e7.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameBorelChangeVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrameTri
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrameTri_dualMap_comp_epsMul__eb2e8f60b359 {S F : Type} [CommRing S] [CommRing F] (ψ : S →+* F) (a : S) :
    (Formalism.L2.Pj.dualMap ψ).comp (ReciprocityTheory.ChartRestriction.G.Geo.Tor.epsMul a) =
      (GlobalTheory.CompanionTheory.Ar.epsMul (ψ a)).comp (Formalism.L2.Pj.dualMap ψ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«FrameTri».«dualMap_comp_epsMul'» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrameTri_dualMap_comp_epsMul__eb2e8f60b359
