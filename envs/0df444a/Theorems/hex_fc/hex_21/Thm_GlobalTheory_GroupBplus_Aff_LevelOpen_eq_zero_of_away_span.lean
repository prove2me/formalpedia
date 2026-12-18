-- Prove2me | Theorems.hex_fc.hex_21.Thm_GlobalTheory_GroupBplus_Aff_LevelOpen_eq_zero_of_away_span
-- name    : GlobalTheory.GroupBplus.Aff.LevelOpen.eq_zero_of_away_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T03:11:34.598725+00:00
-- url     : https://prove2.me/theorems/fc21b7eb-c170-5370-a21e-054460876ec1
-- title:
--   Level Open: eq zero of away span
-- statement:
--   The Level Open construction uses the eq zero of away span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointOfHopfOrder.lean#L49-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointOfHopfOrder.lean#L49-L69

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_38.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPrechartStatement
import Definitions.hex_d3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartGroupStatement
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionKernelFinitePresentationStatement
import Definitions.hex_8f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartIsLocalizationAway
import Definitions.hex_6a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfEvalEq
import Definitions.hex_e7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionMemOpenShrink
import Definitions.hex_5c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsGlueAway
import Definitions.hex_1c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOfHopfOrder
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.LevelOpen
variable {R : Type} [CommRing R]

theorem GlobalTheory.GroupBplus.Aff.LevelOpen.eq_zero_of_away_span {B : Type} [CommRing B] {Idx : Type} (b : Idx → B) (hb : Ideal.span (Set.range b) = ⊤) (x : B)
    (hx : ∀ i, algebraMap B (Localization.Away (b i)) x = 0) : x = 0 := by sorry
