-- Prove2me | Theorems.hex_ff.hex_a5.Thm_GlobalTheory_GroupBplus_Aff_ModelWeil_spMap_apply
-- name    : GlobalTheory.GroupBplus.Aff.ModelWeil.spMap_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:35:16.642066+00:00
-- url     : https://prove2.me/theorems/ffa53221-6de1-553d-ad37-ea005182a5be
-- title:
--   Model Weil: sp Map apply
-- statement:
--   The Model Weil construction uses the sp Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PelPDivisibleExtensionTate.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PelPDivisibleExtensionTate.lean#L21-L23

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_8c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalWeilPairingEq
import Definitions.hex_2d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOneLeft
import Definitions.hex_52.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointSection
import Definitions.hex_06.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparate
import Definitions.hex_bd.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubWeilEqTransport
import Definitions.hex_0f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitCubWeilTorsMap
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelPDivisibleExtensionTate
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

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
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.ModelWeil

theorem GlobalTheory.GroupBplus.Aff.ModelWeil.spMap_apply {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : Sp B) :
    spMap f x = PrimeSpectrum.comap f x := by sorry
